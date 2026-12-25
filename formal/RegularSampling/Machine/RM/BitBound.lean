/-
  M5, LOOP programs: a coarse, linear bit bound for straight-line programs.

  `LE.bm`/`LS.bm` bound intermediate bit sizes syntactically, but their nested `max`es are hard to evaluate for large
  programs. Counting nodes gives a coarser bound without `max`: an expression with `nn` nodes and constants of at most
  `C` bits computes values of at most `nn · (M + C + 1)` bits from registers of at most `M` bits (`LE.bm_le_nn`), and
  a straight-line program's bound `gb` is a composition of such linear maps (`LS.bm_le_gb`).
-/
import RegularSampling.Machine.RM.NBound

namespace RegularSampling

namespace RM

namespace LE

variable {a : ℕ}

/-- The number of nodes. -/
def nn : LE a → ℕ
  | var _ => 1
  | const _ => 1
  | bin _ x y => x.nn + y.nn + 1

/-- The largest constant's bits. -/
def mc : LE a → ℕ
  | var _ => 0
  | const c => Nat.size c
  | bin _ x y => max x.mc y.mc

theorem one_le_nn (e : LE a) : 1 ≤ e.nn := by cases e <;> simp [nn]

theorem bb_le_nn (M C : ℕ) : ∀ e : LE a, e.mc ≤ C → e.bb M ≤ e.nn * (M + C + 1)
  | var _, _ => by simp only [bb, nn]; omega
  | const c, h => by simp only [bb, nn, mc] at h ⊢; omega
  | bin o x y, h => by
    simp only [mc, max_le_iff] at h
    have hx := bb_le_nn M C x h.1
    have hy := bb_le_nn M C y h.2
    have ho : o.bb (x.bb M) (y.bb M) ≤ x.bb M + y.bb M + 1 := by cases o <;> simp [BOp.bb] <;> omega
    simp only [bb, nn]
    nlinarith

theorem bm_le_nn (M C : ℕ) : ∀ e : LE a, e.mc ≤ C → e.bm M ≤ e.nn * (M + C + 1)
  | var _, _ => by simp [bm]
  | const c, h => by simp only [bm, nn, mc] at h ⊢; omega
  | bin o x y, h => by
    have h' := h
    simp only [mc, max_le_iff] at h'
    have hx := bm_le_nn M C x h'.1
    have hy := bm_le_nn M C y h'.2
    have hb := bb_le_nn M C (bin o x y) h
    simp only [bm, nn, max_le_iff]
    simp only [bb, nn] at hb
    refine ⟨⟨by nlinarith, by nlinarith⟩, hb⟩

end LE

namespace LS

variable {a : ℕ}

/-- The largest constant's bits. -/
def mc : LS a → ℕ
  | skip => 0
  | assign _ e => e.mc
  | seq s₁ s₂ => max s₁.mc s₂.mc
  | ite c s₁ s₂ => max c.mc (max s₁.mc s₂.mc)
  | rep n s => max n.mc s.mc

/-- The linear bit bound of a straight-line program. -/
def gb (C : ℕ) : LS a → ℕ → ℕ
  | skip, M => M
  | assign _ e, M => M + e.nn * (M + C + 1)
  | seq s₁ s₂, M => s₂.gb C (s₁.gb C M)
  | ite c s₁ s₂, M => c.nn * (M + C + 1) + s₁.gb C M + s₂.gb C M
  | rep _ _, M => M

theorem le_gb (C : ℕ) : ∀ (s : LS a) (M : ℕ), M ≤ s.gb C M
  | skip, _ => le_rfl
  | assign _ _, _ => Nat.le_add_right _ _
  | seq s₁ s₂, M => (le_gb C s₁ M).trans (le_gb C s₂ _)
  | ite c s₁ _, M => (le_gb C s₁ M).trans (by simp only [gb]; omega)
  | rep _ _, _ => le_rfl

theorem gb_mono (C : ℕ) : ∀ (s : LS a) {M M' : ℕ}, M ≤ M' → s.gb C M ≤ s.gb C M'
  | skip, _, _, h => h
  | assign _ e, _, _, h => by simp only [gb]; nlinarith
  | seq s₁ s₂, _, _, h => gb_mono C s₂ (gb_mono C s₁ h)
  | ite c s₁ s₂, _, _, h => by
    simp only [gb]
    have := gb_mono C s₁ h; have := gb_mono C s₂ h
    nlinarith
  | rep _ _, _, _, h => h

theorem bv_bm_le_gb (C : ℕ) : ∀ (s : LS a), s.Straight → s.mc ≤ C → ∀ M, s.bv M ≤ s.gb C M ∧ s.bm M ≤ s.gb C M
  | skip, _, _, M => by simp [bv, bm, gb]
  | assign _ e, _, h, M => by
    simp only [mc] at h
    have h1 := LE.bb_le_nn M C e h
    have h2 := LE.bm_le_nn M C e h
    simp only [bv, bm, gb]
    exact ⟨max_le (Nat.le_add_right _ _) (by omega), by omega⟩
  | seq s₁ s₂, hs, h, M => by
    simp only [mc, max_le_iff] at h
    obtain ⟨b1, m1⟩ := bv_bm_le_gb C s₁ hs.1 h.1 M
    obtain ⟨b2, m2⟩ := bv_bm_le_gb C s₂ hs.2 h.2 (s₁.bv M)
    have hm := gb_mono C s₂ b1
    simp only [bv, bm, gb]
    exact ⟨b2.trans hm, max_le (m1.trans (le_gb C s₂ _)) (m2.trans hm)⟩
  | ite c s₁ s₂, hs, h, M => by
    simp only [mc, max_le_iff] at h
    obtain ⟨b1, m1⟩ := bv_bm_le_gb C s₁ hs.1 h.2.1 M
    obtain ⟨b2, m2⟩ := bv_bm_le_gb C s₂ hs.2 h.2.2 M
    have hc := LE.bm_le_nn M C c h.1
    simp only [bv, bm, gb]
    exact ⟨max_le (by omega) (by omega), max_le (by omega) (max_le (by omega) (by omega))⟩
  | rep _ _, hs, _, _ => absurd hs (by simp [Straight])

/-- **The linear bit bound**: a straight-line program run from registers of at most `M` bits computes values of at
most `gb C M` bits, if its constants have at most `C` bits. -/
theorem mb_le_gb (C : ℕ) (s : LS a) (hs : s.Straight) (hc : s.mc ≤ C) (σ : Fin a → ℕ) (M : ℕ)
    (hσ : ∀ i, Nat.size (σ i) ≤ M) : s.mb σ ≤ s.gb C M :=
  (LS.size_exec_le s hs σ hσ).2.trans (bv_bm_le_gb C s hs hc M).2

/-- And its results. -/
theorem size_exec_le_gb (C : ℕ) (s : LS a) (hs : s.Straight) (hc : s.mc ≤ C) (σ : Fin a → ℕ) (M : ℕ)
    (hσ : ∀ i, Nat.size (σ i) ≤ M) : ∀ i, Nat.size (s.exec σ i) ≤ s.gb C M :=
  fun i => ((LS.size_exec_le s hs σ hσ).1 i).trans (bv_bm_le_gb C s hs hc M).1

end LS

end RM

end RegularSampling
