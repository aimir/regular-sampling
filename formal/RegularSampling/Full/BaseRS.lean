/-
  Lemma BASE on the machine: the BASE part as a randomized program.

  `basePart` runs the setup, the counting rounds and the count lookup (`bPre`, deterministic), draws a uniform index
  below the count (`unifRS` on the first nine auxiliary registers), and unranks the index and writes the output
  (`bPost`, deterministic). Every value stays below `VB n m = 2^((n+8)^4 4^m)` (`dpb_VB`). At a node with a
  completion it implements drawing a uniform completion (`impl_baseNBB`).
-/
import RegularSampling.Full.BaseGlue
import RegularSampling.Full.FBpLeaf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand BaseCount BaseNode

noncomputable section

/-! ### The program -/

def bPre : LS NBB := .seq bSetupL (.seq dpL bNL)
def bPost : LS NBB := .seq unL bOutL

/-- The uniform index's registers: the first nine auxiliary registers. -/
def umap (i : Fin 9) : Fin NBB := AX (Fin.castLE (by norm_num) i)

theorem umap_inj : Function.Injective umap := fun i j h => by
  unfold umap at h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.coe_castLE] at this
  exact Fin.ext (by omega)

def basePart : RS NBB := .seq (.det bPre) (.seq (unifRS.rename umap) (.det bPost))

theorem bPre_mc : bPre.mc ≤ 3 := by decide
theorem bPost_mc : bPost.mc ≤ 3 := by decide

/-! ### The value bound -/

/-- The value bound at a node with `m` residual vertices. -/
def VB (n m : ℕ) : ℕ := 2 ^ ((n + 8) ^ 4 * 4 ^ m)

section VB

variable {n m : ℕ}

theorem n8_le : (n + 8) ^ 4 ≤ (n + 8) ^ 4 * 4 ^ m := Nat.le_mul_of_pos_right _ (by positivity)

theorem poly_le : n * n + n + 4 * (n + 2) ^ 3 + 8 ≤ (n + 8) ^ 4 := by
  nlinarith [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n)]

theorem le_VB {y x : ℕ} (hy : y < 2 ^ x) (hx : x ≤ (n + 8) ^ 4) : y ≤ VB n m :=
  hy.le.trans (Nat.pow_le_pow_right (by norm_num) (hx.trans n8_le))

theorem two_pow_le_VB {x : ℕ} (hx : x ≤ (n + 8) ^ 4) : 2 ^ x ≤ VB n m :=
  Nat.pow_le_pow_right (by norm_num) (hx.trans n8_le)

theorem dpb_VB (hm : m ≤ n) : DPB (VB n m) m (n + 1) (2 ^ (m * m + 1)) (4 ^ m) where
  hB := by omega
  hkmB := by omega
  hq4 := rfl
  hBT := rfl
  hBV := le_VB (Nat.lt_two_pow_self) (by have := @poly_le n; nlinarith)
  hB2 := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)) _).trans ?_
    rw [← pow_mul]
    refine two_pow_le_VB ((Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 hm)).trans ?_)
    have := @poly_le n; nlinarith
  h2 := two_pow_le_VB (by have := @poly_le n; nlinarith)
  hTV := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h4 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hmm : m * m ≤ n * n := Nat.mul_le_mul hm hm
    have h2 : 2 * (m * m + 1) ≤ (n + 8) ^ 4 := by have := @poly_le n; nlinarith
    calc (m * m + 1) * (4 ^ m + 1) ≤ (m * m + 1) * (2 * 4 ^ m) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (m * m + 1) * 4 ^ m := by ring
      _ ≤ (n + 8) ^ 4 * 4 ^ m := Nat.mul_le_mul_right _ h2
  hkmV := le_VB (Nat.lt_two_pow_self) (by have := @poly_le n; nlinarith)

theorem one_le_VB : 1 ≤ VB n m := Nat.one_le_two_pow

end VB

/-! ### The uniform index's registers -/

section Unif

variable (t : Fin 14 → ℕ) (g : Fin GN → ℕ) (k : Fin KN → ℕ)

theorem bstate_umap (N : ℕ) : bstate t g (aX 0 N 0 0 0 0 0 0 0 0 0 0) k ∘ umap = bernIn 0 N := by
  funext i
  simp only [Function.comp, umap, bstate_AR]
  fin_cases i <;> rfl

theorem merge_umap (N r : ℕ) :
    merge umap (bstate t g (aX 0 N 0 0 0 0 0 0 0 0 0 0) k) (unifOut N r) = bstate t g (aX 0 N 0 r 0 0 0 0 0 0 0 0) k := by
  refine merge_eq_of umap_inj _ _ _ (fun i => ?_) (fun j hj => ?_)
  · simp only [umap, bstate_AR]
    fin_cases i <;> rfl
  · have h3 : bstate t g (aX 0 N 0 r 0 0 0 0 0 0 0 0) k = Function.update (bstate t g (aX 0 N 0 0 0 0 0 0 0 0 0 0) k) (AX 3) r := by
      rw [bstate_uAR]
      congr 1
      funext i; fin_cases i <;> rfl
    rw [h3, Function.update_of_ne (fun h => hj 3 (by rw [h]; rfl))]

end Unif

/-! ### Implementation helpers -/

theorem Impl.bind_pure_l {α β γ : Type} {e : ℕ} {p : Rand α} {a : β} {q : β → Rand γ} {F : γ → α} {K : ℝ≥0∞}
    (h : Impl p (q a) F K e) : Impl p (Rand.bind (Rand.pure a) q) F K e := by
  refine ⟨fun G => by rw [h.1 G, tsum_bind, tsum_rpure], ?_⟩
  rw [cost_bind, cost_pure, zero_add, tsum_rpure]
  exact h.2

theorem mem_of_uniform {α : Type} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) {a : α}
    (h : (Rand.uniform s).dist a ≠ 0) : a ∈ s := by
  by_contra ha
  rw [uniform_dist s hs, if_neg ha] at h
  exact h rfl

/-! ### The states -/

/-- The top registers after an attempt (and, for `inl`, of a node). -/
def topOf (n d c : ℕ) : RegNode n ⊕ Option (Fin n → Fin n → Bool) → Fin 14 → ℕ
  | .inl v' => topR n d (encE v'.E) (encA v'.A) 0 1 1 c 0 0 0 0 0 0
  | .inr none => topR n d 0 0 0 0 1 c 0 0 0 0 0 0
  | .inr (some H) => topR n d 0 0 (encA H) 0 0 c 0 0 0 0 0 0

/-- The BASE part's exit states. -/
def exitB (n d c : ℕ) (x : RegNode n ⊕ Option (Fin n → Fin n → Bool)) : Fin NBB → ℕ :=
  bstate (topOf n d c x) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0)
    (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

/-- The BASE part's entry state: the node with the type code. -/
def entB {n : ℕ} (d c ty : ℕ) (v : RegNode n) : Fin NBB → ℕ :=
  bstate (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

/-- The steps of `bPre`. -/
def SPre (n m : ℕ) : ℕ :=
  n * (72 * n + 1000 + 6) + 2000 + (SDP m (4 ^ m) + (m * (126 * m + 400 + 6) + 12 * 4 ^ m + 1000))

/-- The BASE part's cost bound. -/
def KB (k n m : ℕ) : ℝ≥0∞ :=
  24 * (KR k (Nat.size (VB n m)) : ℝ≥0∞) * (4 + 1) + (detK k 0 (SUn m n + 1000) (Nat.size (VB n m)) 3 bPost.nnm : ℝ≥0∞) +
    (detK k 0 (SPre n m) (Nat.size (VB n m)) 3 bPre.nnm : ℝ≥0∞)

/-! ### The implementation -/

section Impl

variable (Θ : FullParams) {n : ℕ} (d c : ℕ) (v : RegNode n)

set_option maxHeartbeats 4000000 in
/-- **The BASE part draws a uniform completion.** -/
theorem impl_baseNBB (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    (hne : (v.completions d).Nonempty) (hdn : d ≤ n) (hc : c ≤ 1) {ty : ℕ} (hty : ty ≤ 5) (k : ℕ) {e : ℕ}
    (he : 54 ≤ e) :
    Impl (basePart.den k 0 (entB d c ty v))
      (Rand.bind (Rand.uniform (v.completions d)) fun G =>
        Rand.bind (Rand.pure (some G)) fun o => Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool)))
      (exitB n d c) (KB k n v.m) e := by
  classical
  have hv := Θ.visitable_consistent d hvis
  have hmn := m_le v
  have hb := dpb_VB (n := n) hmn
  have hP8 := @poly_le n
  have hV1 : 1 ≤ VB n v.m := one_le_VB
  have hnV : n ≤ VB n v.m := le_VB (Nat.lt_two_pow_self) (by nlinarith)
  have hdV : d ≤ VB n v.m := hdn.trans hnV
  have hcV : c ≤ VB n v.m := hc.trans hV1
  have hEV : encE v.E ≤ VB n v.m := le_VB (encE_lt _) (by nlinarith)
  have hAV : encA v.A ≤ VB n v.m := le_VB (encA_lt _) (by nlinarith)
  have htyV : ty ≤ VB n v.m := hty.trans (le_VB (x := 3) (by norm_num) (by nlinarith))
  have hnn : 2 ^ (n * n) ≤ VB n v.m := two_pow_le_VB (by nlinarith)
  have hcard : (v.completions d).card ≤ 2 ^ (n * n) := by
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    simp [← pow_mul]
  have hNV : (v.completions d).card ≤ VB n v.m := hcard.trans hnn
  have hmV : v.m ≤ VB n v.m := hmn.trans hnV
  have hBV : n + 1 ≤ VB n v.m := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hPV : arr (n + 1) (posN v) v.m ≤ VB n v.m := by
    rw [← setP_enc, ← setM_enc v]
    exact (setP_lt (by omega) (by omega)).le.trans (by rw [setM_enc]; exact hb.powB (by omega))
  have hYV : arr (n + 1) (yN v d) v.m ≤ VB n v.m := by
    rw [← setY_enc, ← setM_enc v]
    exact (setY_lt (by omega)).le.trans (by rw [setM_enc]; exact hb.powB (by omega))
  have hTV : arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m) ≤ VB n v.m :=
    (tab_lt rfl (Or.inr rfl) le_rfl).le.trans (hb.powT (by omega))
  have ht0 : msz (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) ≤ Nat.size (VB n v.m) := by
    apply msz_topR_le'
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    exact ⟨hnV, hdV, hEV, hAV, Nat.zero_le _, hV1, hV1, hcV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have ha0 : msz (aX 0 0 0 0 0 0 0 0 0 0 0 0) ≤ Nat.size (VB n v.m) := msz_aX_le_zero
  -- the deterministic prefix
  have h1 := run_bSetupL (V := VB n v.m) (n := n) (d := d) (E := encE v.E) (A := encA v.A) (o := 0) (r := 1) (f := 1)
    (c := c) (x8 := 0) (x9 := 0) (x10 := 0) (x11 := 0) (x12 := 0) (x13 := 0) (ty := ty)
    (two_pow_le_VB poly_le) (encE_lt _) (encA_lt _) hdn ht0 htyV
  rw [setM_enc, setP_enc, setY_enc] at h1
  have h2 := run_dpL (V := VB n v.m) (ty := ty) (P := arr (n + 1) (posN v) v.m) (Y := arr (n + 1) (yN v d) v.m)
    (t := topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) (a := aX 0 0 0 0 0 0 0 0 0 0 0 0) hb
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; exact ⟨htyV, hPV, hYV⟩)
    ht0 ha0
  have h3 := run_bNL (V := VB n v.m) (ty := ty) (P := arr (n + 1) (posN v) v.m) (Y := arr (n + 1) (yN v d) v.m)
    (T := arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m))
    (t := topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) hb
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        exact ⟨htyV, hPV, hYV, hTV⟩) ht0
  rw [count_enc hv hne hdn] at h3
  have hpre : LS.Run bPre _ _ _ _ := h1.seq (h2.seq h3)
  -- the uniform index
  have hu := unifRS_uniform k (max 0 (mszOut umap (bstate (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0)
      (gS ty v.m (n + 1) (arr (n + 1) (posN v) v.m) (arr (n + 1) (yN v d) v.m) 0 0 0 (2 ^ (v.m * v.m + 1)) (4 ^ v.m)
        (arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (aX 0 (v.completions d).card 0 0 0 0 0 0 0 0 0 0)
      (kS (n + 1) v.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))
    (v.completions d) hne (bidx v d) (fun G hG => bidx_lt hv hG) (bidx_inj hv) he
  rw [← bstate_umap] at hu
  have hur := Impl.rename umap_inj k 0 unifRS _ hu
  -- the deterministic suffix
  have hz : ∀ i, v.m ≤ i → yN v d i = 0 := fun i hi => yN_zero v d hi
  have hym : ∀ i < v.m, yN v d i < v.m := fun i hi => by
    have := yN_ep v d ⟨i, hi⟩
    simp only at this
    rw [this]; exact ypos_lt hv hne _
  have hb2 := Impl.bind hur (k₁ := (RS.det bPost).den k 0)
    (k₂ := fun G => Rand.bind (Rand.pure (some G)) fun o =>
      Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool)))
    (G' := exitB n d c) (K' := (detK k 0 (SUn v.m n + 1000) (Nat.size (VB n v.m)) 3 bPost.nnm : ℝ≥0∞))
    (fun G hG' => by
      have hG := mem_of_uniform hne hG'
      rw [merge_umap]
      have hr0 : bidx v d G < gcN v.m (yN v d) := by rw [gcN_enc hv]; exact bidx_lt hv hG
      have hr0V : bidx v d G ≤ VB n v.m := ((bidx_lt hv hG).trans_le hNV).le
      have hHB : v.m * (v.m * 2 ^ (n * n + 1)) ≤ VB n v.m := by
        have hm2 : v.m < 2 ^ v.m := Nat.lt_two_pow_self
        calc v.m * (v.m * 2 ^ (n * n + 1)) ≤ 2 ^ v.m * (2 ^ v.m * 2 ^ (n * n + 1)) :=
              Nat.mul_le_mul hm2.le (Nat.mul_le_mul_right _ hm2.le)
          _ = 2 ^ (v.m + (v.m + (n * n + 1))) := by ring
          _ ≤ VB n v.m := two_pow_le_VB (by nlinarith)
      have h4 := run_unL (V := VB n v.m) (km := v.m) (B := n + 1) (BT := 2 ^ (v.m * v.m + 1)) (q4 := 4 ^ v.m)
        (ty := ty) (P := arr (n + 1) (posN v) v.m) (Y := arr (n + 1) (yN v d) v.m)
        (T := arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m)) (n := n) (r0 := bidx v d G)
        (N := (v.completions d).card) (y0 := yN v d) (P' := posN v)
        (t := topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) hb rfl (fun hm => posN_lt v hm) (by omega) hym hz
        hr0 (fun c' hc' hl => tab_tval rfl c' hc' hl) hnn hHB hr0V hNV rfl rfl
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
            exact ⟨htyV, hPV, hYV, hTV⟩) ht0
      have hGV : encA G ≤ VB n v.m := le_VB (encA_lt _) (by nlinarith)
      have hsum := out_enc Θ hvis hG
      have h5 := run_bOutL (V := VB n v.m) (n := n) (d := d) (E := encE v.E) (A := encA v.A) (o := 0) (r := 1)
        (f := 1) (c := c) (x8 := 0) (x9 := 0) (x10 := 0) (x11 := 0) (x12 := 0) (x13 := 0) (ty := ty) (km := v.m)
        (B := n + 1) (P := arr (n + 1) (posN v) v.m) (Y := arr (n + 1) (yN v d) v.m) (BT := 2 ^ (v.m * v.m + 1))
        (q4 := 4 ^ v.m) (T := arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m))
        (H := uH v.m (yN v d) (bidx v d G) (posN v) n v.m)
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
            rw [hsum]
            exact ⟨htyV, hmV, hBV, hPV, hYV, hBTV, hq4V, hTV, (Nat.le_add_left _ _).trans (hsum ▸ hGV), hGV⟩)
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
            exact ⟨hnV, hdV, hEV, hAV, Nat.zero_le _, hV1, hV1, hcV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
              Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
      rw [hsum] at h5
      have hpost := h4.seq h5
      have hσ : msz (bstate (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0)
          (gS ty v.m (n + 1) (arr (n + 1) (posN v) v.m) (arr (n + 1) (yN v d) v.m) 0 0 0 (2 ^ (v.m * v.m + 1)) (4 ^ v.m)
            (arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
          (aX 0 (v.completions d).card 0 (bidx v d G) 0 0 0 0 0 0 0 0)
          (kS (n + 1) v.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) ≤ Nat.size (VB n v.m) := by
        refine msz_bstate_le _ _ _ _ ht0 ?_ ?_ ?_
        · apply msz_gS_le
          simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          exact ⟨htyV, hmV, hBV, hPV, hYV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hBTV, hq4V, hTV, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _⟩
        · apply msz_aX_le
          simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          exact ⟨Nat.zero_le _, hNV, Nat.zero_le _, hr0V, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        · apply msz_kS_le
          simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          exact ⟨hBV, hmV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      exact Impl.bind_pure_l (Impl.det_run (e := e) hpost 3 bPost_mc hσ k 0 (x := Sum.inr (some G)) rfl))
  have hσ0 : msz (entB d c ty v) ≤ Nat.size (VB n v.m) := by
    refine msz_bstate_le _ _ _ _ ht0 ?_ ha0 ?_
    · apply msz_gS_le
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      exact ⟨htyV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · exact (msz_kS_le (V := 0) (by simp)).trans (Nat.zero_le _)
  have hpt := Impl.pt_bind (k := (RS.seq (unifRS.rename umap) (.det bPost)).den k 0)
    (RS.det_point k 0 bPre _) (RS.cost_det_run hpre 3 bPre_mc hσ0 k 0) (by rw [hpre.exec]; exact hb2)
  have hσ1 : msz (bstate (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0)
      (gS ty v.m (n + 1) (arr (n + 1) (posN v) v.m) (arr (n + 1) (yN v d) v.m) 0 0 0 (2 ^ (v.m * v.m + 1)) (4 ^ v.m)
        (arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (aX 0 (v.completions d).card 0 0 0 0 0 0 0 0 0 0)
      (kS (n + 1) v.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) ≤ Nat.size (VB n v.m) := by
    refine msz_bstate_le _ _ _ _ ht0 ?_ ?_ ?_
    · apply msz_gS_le
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      exact ⟨htyV, hmV, hBV, hPV, hYV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hBTV, hq4V, hTV, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _⟩
    · apply msz_aX_le
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      exact ⟨Nat.zero_le _, hNV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · apply msz_kS_le
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      exact ⟨hBV, hmV, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hKR := RM.Comp.KR_mono (k := k) (max_le (Nat.zero_le _) ((mszOut_le_msz (f := umap) _).trans hσ1))
  have hKu : 24 * (KR k (max 0 (mszOut umap (bstate (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0)
      (gS ty v.m (n + 1) (arr (n + 1) (posN v) v.m) (arr (n + 1) (yN v d) v.m) 0 0 0 (2 ^ (v.m * v.m + 1)) (4 ^ v.m)
        (arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (aX 0 (v.completions d).card 0 0 0 0 0 0 0 0 0 0)
      (kS (n + 1) v.m 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))) : ℝ≥0∞) * (4 + 1) ≤
      24 * (KR k (Nat.size (VB n v.m)) : ℝ≥0∞) * (4 + 1) := by
    gcongr
  exact hpt.mono (add_le_add (add_le_add hKu le_rfl) le_rfl)

end Impl

end

end FullParams

end RegularSampling
