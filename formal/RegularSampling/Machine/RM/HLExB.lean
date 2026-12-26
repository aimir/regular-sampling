/-
  M5, certified numerics: bounds for HL expressions.

  `Sd L K μ e ρ σ` collects the side conditions of a run: constants, globals and array entries read are at most
  `2^μ` in modulus, indices lie in `[0, L)`, divisors are positive and loop counts at most `K` (in the branches
  taken). `lg K μ e B` bounds the value by `2^lg` from exponents `B` of the locals (`ev_le`), and `lgA` bounds every
  intermediate value. **`ok_of_sd`**: the side conditions and `2^lgA < O` give `Ok`.
-/
import RegularSampling.Machine.RM.HLEx

namespace RegularSampling

namespace RM

namespace HL

open Finset

variable {a b : ℕ} {O L : ℕ}

/-! ### Folds -/

/-- The exponent of an operation's result. -/
def opLg (o : Op) (x y : ℕ) : ℕ :=
  match o with
  | .add => max x y + 1
  | .sub => max x y + 1
  | .mul => x + y
  | .div => x
  | .mod => y
  | .lt => 0
  | .eq => 0

theorem opLg_le' (o : Op) (x y : ℕ) : opLg o x y ≤ x + y + 1 := by
  cases o <;> simp only [opLg] <;> omega

theorem two_pow_mono {x y : ℕ} (h : x ≤ y) : (2 : ℤ) ^ x ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) h

theorem opLg_le (o : Op) {x y : ℤ} {l₁ l₂ : ℕ} (hx : |x| ≤ 2 ^ l₁) (hy : |y| ≤ 2 ^ l₂)
    (hd : (o = .div ∨ o = .mod) → 0 < y) : |o.f x y| ≤ 2 ^ opLg o l₁ l₂ := by
  have h1 : (2 : ℤ) ^ l₁ ≤ 2 ^ max l₁ l₂ := two_pow_mono (le_max_left _ _)
  have h2 : (2 : ℤ) ^ l₂ ≤ 2 ^ max l₁ l₂ := two_pow_mono (le_max_right _ _)
  have h3 : (2 : ℤ) ^ (max l₁ l₂ + 1) = 2 * 2 ^ max l₁ l₂ := by ring
  cases o with
  | add => simp only [Op.f, opLg]; rw [h3]; exact (abs_add_le _ _).trans (by linarith)
  | sub => simp only [Op.f, opLg]; rw [h3]; exact (abs_sub _ _).trans (by linarith)
  | mul => simp only [Op.f, opLg]; rw [abs_mul, pow_add]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  | div => simp only [Op.f, opLg]; exact (Int.abs_ediv_le_abs x y).trans hx
  | mod =>
    simp only [Op.f, opLg]
    have hy0 := hd (Or.inr rfl)
    rw [abs_of_nonneg (Int.emod_nonneg _ hy0.ne')]
    exact (Int.emod_lt_of_pos _ hy0).le.trans ((le_abs_self y).trans hy)
  | lt => simp only [Op.f, opLg]; split_ifs <;> simp
  | eq => simp only [Op.f, opLg]; split_ifs <;> simp

theorem foldR_le (o : Op) {c₀ : ℤ} {F : ℕ → ℤ} {μ l N : ℕ} (hc : |c₀| ≤ 2 ^ μ) (hF : ∀ j < N, |F j| ≤ 2 ^ l)
    (hd : ∀ j < N, (o = .div ∨ o = .mod) → 0 < F j) : ∀ j ≤ N, |foldR o c₀ F j| ≤ 2 ^ (μ + j * (l + 1))
  | 0, _ => by rw [foldR]; simpa using hc
  | j + 1, hj => by
    have ih := foldR_le o hc hF hd j (by omega)
    rw [foldR]
    refine (opLg_le o ih (hF j (by omega)) (hd j (by omega))).trans (two_pow_mono ?_)
    have := opLg_le' o (μ + j * (l + 1)) l
    nlinarith

/-- The iterated exponent of `iter`. -/
def itB (F : ℕ → ℕ) (β₀ : ℕ) (j : ℕ) : ℕ := (fun β => max β (F β))^[j] β₀

theorem itB_succ (F : ℕ → ℕ) (β₀ j : ℕ) : itB F β₀ (j + 1) = max (itB F β₀ j) (F (itB F β₀ j)) := by
  unfold itB; rw [Function.iterate_succ_apply']

theorem itB_mono (F : ℕ → ℕ) (β₀ : ℕ) {i j : ℕ} (h : i ≤ j) : itB F β₀ i ≤ itB F β₀ j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · rw [itB_succ]; exact (ih (by omega)).trans (le_max_left _ _)
    · rw [show i = j + 1 by omega]

namespace Ex

/-- **Side conditions** of a run. -/
def Sd (L K μ : ℕ) : Ex a b → List ℤ → St a b → Prop
  | .c z, _, _ => |z| ≤ 2 ^ μ
  | .v x, _, σ => |σ.s x| ≤ 2 ^ μ
  | .l _, _, _ => True
  | .get A i, ρ, σ => Sd L K μ i ρ σ ∧ 0 ≤ i.ev ρ σ ∧ i.ev ρ σ < L ∧ |σ.A A (i.ev ρ σ).toNat| ≤ 2 ^ μ
  | .op o e₁ e₂, ρ, σ => Sd L K μ e₁ ρ σ ∧ Sd L K μ e₂ ρ σ ∧ ((o = .div ∨ o = .mod) → 0 < e₂.ev ρ σ)
  | .ite d e₁ e₂, ρ, σ => Sd L K μ d ρ σ ∧ (d.ev ρ σ ≠ 0 → Sd L K μ e₁ ρ σ) ∧ (d.ev ρ σ = 0 → Sd L K μ e₂ ρ σ)
  | .fold o c₀ n e, ρ, σ => Sd L K μ n ρ σ ∧ |c₀| ≤ 2 ^ μ ∧ (n.ev ρ σ).toNat ≤ K ∧
      ∀ j < (n.ev ρ σ).toNat, Sd L K μ e ((j : ℤ) :: ρ) σ ∧ ((o = .div ∨ o = .mod) → 0 < e.ev ((j : ℤ) :: ρ) σ)
  | .iter c₀ n e, ρ, σ => Sd L K μ c₀ ρ σ ∧ Sd L K μ n ρ σ ∧ (n.ev ρ σ).toNat ≤ K ∧
      ∀ j < (n.ev ρ σ).toNat,
        Sd L K μ e (iterR (c₀.ev ρ σ) (fun g i => e.ev (g :: (i : ℤ) :: ρ) σ) j :: (j : ℤ) :: ρ) σ
  | .lett e₁ e₂, ρ, σ => Sd L K μ e₁ ρ σ ∧ Sd L K μ e₂ (e₁.ev ρ σ :: ρ) σ

/-- The exponent of the value. -/
def lg (K μ : ℕ) : Ex a b → List ℕ → ℕ
  | .c _, _ => μ
  | .v _, _ => μ
  | .l k, B => B.getD k μ
  | .get _ _, _ => μ
  | .op o e₁ e₂, B => opLg o (lg K μ e₁ B) (lg K μ e₂ B)
  | .ite _ e₁ e₂, B => max (lg K μ e₁ B) (lg K μ e₂ B)
  | .fold _ _ _ e, B => μ + K * (lg K μ e (μ :: B) + 1)
  | .iter c₀ _ e, B => itB (fun β => lg K μ e (β :: μ :: B)) (lg K μ c₀ B) K
  | .lett e₁ e₂, B => lg K μ e₂ (lg K μ e₁ B :: B)

/-- The exponent of all intermediate values. -/
def lgA (K μ : ℕ) : Ex a b → List ℕ → ℕ
  | .c _, _ => μ
  | .v _, _ => μ
  | .l k, B => B.getD k μ
  | .get _ i, B => max μ (lgA K μ i B)
  | .op o e₁ e₂, B => max (opLg o (lg K μ e₁ B) (lg K μ e₂ B)) (max (lgA K μ e₁ B) (lgA K μ e₂ B))
  | .ite d e₁ e₂, B => max (lgA K μ d B) (max (lgA K μ e₁ B) (lgA K μ e₂ B))
  | .fold _ _ n e, B => max (μ + K * (lg K μ e (μ :: B) + 1)) (max (lgA K μ n B) (lgA K μ e (μ :: B)))
  | .iter c₀ n e, B => max (max (lgA K μ c₀ B) (lgA K μ n B))
      ((range K).sup fun j => lgA K μ e (itB (fun β => lg K μ e (β :: μ :: B)) (lg K μ c₀ B) j :: μ :: B))
  | .lett e₁ e₂, B => max (lgA K μ e₁ B) (lgA K μ e₂ (lg K μ e₁ B :: B))

/-- **Value bound.** -/
theorem ev_le {σ : St a b} {K μ : ℕ} (hK : K ≤ 2 ^ μ) : ∀ (e : Ex a b) (ρ : List ℤ) (B : List ℕ),
    e.Sd L K μ ρ σ → (∀ k, |ρ.getD k 0| ≤ 2 ^ B.getD k μ) → |e.ev ρ σ| ≤ 2 ^ e.lg K μ B := by
  intro e
  induction e with
  | c z => intro ρ B h _; exact h
  | v x => intro ρ B h _; exact h
  | l k => intro ρ B _ hρ; exact hρ k
  | get A i _ => intro ρ B h _; exact h.2.2.2
  | op o e₁ e₂ ih₁ ih₂ =>
    intro ρ B h hρ
    exact opLg_le o (ih₁ ρ B h.1 hρ) (ih₂ ρ B h.2.1 hρ) h.2.2
  | ite d e₁ e₂ _ ih₁ ih₂ =>
    intro ρ B h hρ
    simp only [ev, lg]
    split_ifs with hc
    · exact (ih₁ ρ B (h.2.1 hc) hρ).trans (two_pow_mono (le_max_left _ _))
    · exact (ih₂ ρ B (h.2.2 (not_not.1 hc)) hρ).trans (two_pow_mono (le_max_right _ _))
  | fold o c₀ n e _ ihe =>
    intro ρ B h hρ
    obtain ⟨-, hc, hNK, hj⟩ := h
    have hF : ∀ j < (n.ev ρ σ).toNat, |e.ev ((j : ℤ) :: ρ) σ| ≤ 2 ^ e.lg K μ (μ :: B) := fun j hjN =>
      ihe _ _ (hj j hjN).1 fun k => by
        rcases k with _ | k
        · simp only [List.getD_cons_zero]
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show j ≤ 2 ^ μ by omega)
        · simpa using hρ k
    have := foldR_le o hc hF (fun j hjN => (hj j hjN).2) _ le_rfl
    refine this.trans (two_pow_mono ?_)
    show μ + (n.ev ρ σ).toNat * (e.lg K μ (μ :: B) + 1) ≤ μ + K * (e.lg K μ (μ :: B) + 1)
    have := Nat.mul_le_mul_right (e.lg K μ (μ :: B) + 1) hNK
    omega
  | iter c₀ n e ihc _ ihe =>
    intro ρ B h hρ
    obtain ⟨hsc, -, hNK, hj⟩ := h
    set G := iterR (c₀.ev ρ σ) (fun g i => e.ev (g :: (i : ℤ) :: ρ) σ)
    set β := itB (fun β => e.lg K μ (β :: μ :: B)) (c₀.lg K μ B)
    have hG : ∀ j ≤ (n.ev ρ σ).toNat, |G j| ≤ 2 ^ β j := by
      intro j hjN
      induction j with
      | zero => exact ihc ρ B hsc hρ
      | succ j ih =>
        have ih' := ih (by omega)
        show |e.ev (G j :: (j : ℤ) :: ρ) σ| ≤ _
        refine (ihe _ (β j :: μ :: B) (hj j (by omega)) fun k => ?_).trans ?_
        · rcases k with _ | _ | k
          · simpa using ih'
          · simp only [List.getD_cons_succ, List.getD_cons_zero]
            rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show j ≤ 2 ^ μ by omega)
          · simpa using hρ k
        · show (2 : ℤ) ^ e.lg K μ (β j :: μ :: B) ≤ 2 ^ β (j + 1)
          rw [show β (j + 1) = max (β j) (e.lg K μ (β j :: μ :: B)) from itB_succ _ _ _]
          exact two_pow_mono (le_max_right _ _)
    exact (hG _ le_rfl).trans (two_pow_mono (itB_mono _ _ hNK))
  | lett e₁ e₂ ih₁ ih₂ =>
    intro ρ B h hρ
    refine ih₂ _ _ h.2 fun k => ?_
    rcases k with _ | k
    · simpa using ih₁ ρ B h.1 hρ
    · simpa using hρ k


/-- **Bounds give `Ok`.** -/
theorem ok_of_sd {σ : St a b} {K μ : ℕ} (hK : K ≤ 2 ^ μ) : ∀ (e : Ex a b) (ρ : List ℤ) (B : List ℕ),
    e.Sd L K μ ρ σ → (∀ k, |ρ.getD k 0| ≤ 2 ^ B.getD k μ) → (2 : ℤ) ^ e.lgA K μ B < O → e.Ok O L K ρ σ := by
  intro e
  induction e with
  | c z => intro ρ B h _ hO; exact lt_of_le_of_lt h hO
  | v x => intro _ _ _ _ _; trivial
  | l k => intro _ _ _ _ _; trivial
  | get A i ih =>
    intro ρ B h hρ hO
    exact ⟨ih ρ B h.1 hρ (lt_of_le_of_lt (two_pow_mono (le_max_right _ _)) hO), h.2.1, h.2.2.1⟩
  | op o e₁ e₂ ih₁ ih₂ =>
    intro ρ B h hρ hO
    simp only [lgA] at hO
    refine ⟨ih₁ ρ B h.1 hρ (lt_of_le_of_lt (two_pow_mono ?_) hO), ih₂ ρ B h.2.1 hρ (lt_of_le_of_lt (two_pow_mono ?_) hO),
      lt_of_le_of_lt ((opLg_le o (ev_le hK e₁ ρ B h.1 hρ) (ev_le hK e₂ ρ B h.2.1 hρ) h.2.2).trans
        (two_pow_mono (le_max_left _ _))) hO, h.2.2⟩
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  | ite d e₁ e₂ ihd ih₁ ih₂ =>
    intro ρ B h hρ hO
    simp only [lgA] at hO
    refine ⟨ihd ρ B h.1 hρ (lt_of_le_of_lt (two_pow_mono (le_max_left _ _)) hO), fun hc => ?_, fun hc => ?_⟩
    · exact ih₁ ρ B (h.2.1 hc) hρ (lt_of_le_of_lt (two_pow_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hO)
    · exact ih₂ ρ B (h.2.2 hc) hρ (lt_of_le_of_lt (two_pow_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hO)
  | fold o c₀ n e ihn ihe =>
    intro ρ B h hρ hO
    simp only [lgA] at hO
    obtain ⟨hsn, hc, hNK, hj⟩ := h
    have hρj : ∀ j < (n.ev ρ σ).toNat, ∀ k, |((j : ℤ) :: ρ).getD k 0| ≤ 2 ^ (μ :: B).getD k μ := fun j hjN k => by
      rcases k with _ | k
      · simp only [List.getD_cons_zero]
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show j ≤ 2 ^ μ by omega)
      · simpa using hρ k
    have hF : ∀ j < (n.ev ρ σ).toNat, |e.ev ((j : ℤ) :: ρ) σ| ≤ 2 ^ e.lg K μ (μ :: B) := fun j hjN =>
      ev_le hK e _ _ (hj j hjN).1 (hρj j hjN)
    have hfo := foldR_le o hc hF (fun j hjN => (hj j hjN).2)
    have h1 : (2 : ℤ) ^ (μ + K * (e.lg K μ (μ :: B) + 1)) < O :=
      lt_of_le_of_lt (two_pow_mono (le_max_left _ _)) hO
    refine ⟨ihn ρ B hsn hρ (lt_of_le_of_lt (two_pow_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hO),
      lt_of_le_of_lt (hc.trans (two_pow_mono (by omega))) h1, hNK, fun j hjN => ⟨?_, ?_, (hj j hjN).2⟩⟩
    · exact ihe _ _ (hj j hjN).1 (hρj j hjN)
        (lt_of_le_of_lt (two_pow_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hO)
    · refine lt_of_le_of_lt ((hfo (j + 1) (by omega)).trans (two_pow_mono ?_)) h1
      have := Nat.mul_le_mul_right (e.lg K μ (μ :: B) + 1) (show j + 1 ≤ K by omega)
      omega
  | iter c₀ n e ihc ihn ihe =>
    intro ρ B h hρ hO
    simp only [lgA] at hO
    obtain ⟨hsc, hsn, hNK, hj⟩ := h
    set G := iterR (c₀.ev ρ σ) (fun g i => e.ev (g :: (i : ℤ) :: ρ) σ)
    set β := itB (fun β => e.lg K μ (β :: μ :: B)) (c₀.lg K μ B)
    have hρj : ∀ j < (n.ev ρ σ).toNat, |G j| ≤ 2 ^ β j →
        ∀ k, |(G j :: (j : ℤ) :: ρ).getD k 0| ≤ 2 ^ (β j :: μ :: B).getD k μ := fun j hjN hGj k => by
      rcases k with _ | _ | k
      · simpa using hGj
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show j ≤ 2 ^ μ by omega)
      · simpa using hρ k
    have hG : ∀ j ≤ (n.ev ρ σ).toNat, |G j| ≤ 2 ^ β j := by
      intro j hjN
      induction j with
      | zero => exact ev_le hK c₀ ρ B hsc hρ
      | succ j ih =>
        show |e.ev (G j :: (j : ℤ) :: ρ) σ| ≤ _
        refine (ev_le hK e _ (β j :: μ :: B) (hj j (by omega)) (hρj j (by omega) (ih (by omega)))).trans ?_
        show (2 : ℤ) ^ e.lg K μ (β j :: μ :: B) ≤ 2 ^ β (j + 1)
        rw [show β (j + 1) = max (β j) (e.lg K μ (β j :: μ :: B)) from itB_succ _ _ _]
        exact two_pow_mono (le_max_right _ _)
    refine ⟨ihc ρ B hsc hρ (lt_of_le_of_lt (two_pow_mono (le_trans (le_max_left _ _) (le_max_left _ _))) hO),
      ihn ρ B hsn hρ (lt_of_le_of_lt (two_pow_mono (le_trans (le_max_right _ _) (le_max_left _ _))) hO), hNK,
      fun j hjN => ihe _ _ (hj j hjN) (hρj j hjN (hG j hjN.le)) (lt_of_le_of_lt (two_pow_mono ?_) hO)⟩
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun j => e.lgA K μ (β j :: μ :: B)) (Finset.mem_range.2 (by omega))
  | lett e₁ e₂ ih₁ ih₂ =>
    intro ρ B h hρ hO
    simp only [lgA] at hO
    refine ⟨ih₁ ρ B h.1 hρ (lt_of_le_of_lt (two_pow_mono (le_max_left _ _)) hO),
      ih₂ _ _ h.2 (fun k => ?_) (lt_of_le_of_lt (two_pow_mono (le_max_right _ _)) hO)⟩
    rcases k with _ | k
    · simpa using ev_le hK e₁ ρ B h.1 hρ
    · simpa using hρ k

/-- No iterations. -/
def ni : Ex a b → Bool
  | .c _ => true
  | .v _ => true
  | .l _ => true
  | .get _ i => i.ni
  | .op _ e₁ e₂ => e₁.ni && e₂.ni
  | .ite d e₁ e₂ => d.ni && e₁.ni && e₂.ni
  | .fold _ _ n e => n.ni && e.ni
  | .iter _ _ _ => false
  | .lett e₁ e₂ => e₁.ni && e₂.ni

/-- A syntactic factor for the value exponent. -/
def W (K : ℕ) : Ex a b → ℕ
  | .c _ => 1
  | .v _ => 1
  | .l _ => 1
  | .get _ _ => 1
  | .op _ e₁ e₂ => e₁.W K + e₂.W K + 1
  | .ite _ e₁ e₂ => e₁.W K + e₂.W K
  | .fold _ _ _ e => 1 + K * (e.W K + 1)
  | .iter _ _ _ => 1
  | .lett e₁ e₂ => e₁.W K * e₂.W K

/-- A syntactic factor for all intermediate exponents. -/
def WA (K : ℕ) : Ex a b → ℕ
  | .c _ => 1
  | .v _ => 1
  | .l _ => 1
  | .get _ i => 1 + i.WA K
  | .op _ e₁ e₂ => e₁.W K + e₂.W K + 1 + e₁.WA K + e₂.WA K
  | .ite d e₁ e₂ => d.WA K + e₁.WA K + e₂.WA K
  | .fold _ _ n e => 1 + K * (e.W K + 1) + n.WA K + e.WA K
  | .iter _ _ _ => 1
  | .lett e₁ e₂ => e₁.WA K + e₁.W K * e₂.WA K

theorem W_pos (K : ℕ) : ∀ e : Ex a b, 1 ≤ e.W K
  | .c _ | .v _ | .l _ | .get _ _ | .iter _ _ _ => le_rfl
  | .op _ _ _ => by simp only [W]; omega
  | .ite _ e₁ _ => by have := W_pos K e₁; simp only [W]; omega
  | .fold _ _ _ _ => by simp only [W]; omega
  | .lett e₁ e₂ => Nat.mul_pos (W_pos K e₁) (W_pos K e₂)

theorem lg_le_W {K μ : ℕ} : ∀ (e : Ex a b), e.ni = true → ∀ (B : List ℕ) (β : ℕ), 1 ≤ β → μ ≤ β →
    (∀ k, B.getD k μ ≤ β) → e.lg K μ B ≤ β * e.W K := by
  intro e
  induction e with
  | c _ | v _ | get _ _ _ => intro _ B β _ hμ _; simp only [lg, W]; omega
  | l k => intro _ B β _ _ hB; simp only [lg, W]; have := hB k; omega
  | op o e₁ e₂ ih₁ ih₂ =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lg, W]
    have h1 := ih₁ hn.1 B β h1β hμ hB
    have h2 := ih₂ hn.2 B β h1β hμ hB
    have := opLg_le' o (e₁.lg K μ B) (e₂.lg K μ B)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  | ite d e₁ e₂ _ ih₁ ih₂ =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lg, W]
    have h1 := ih₁ hn.1.2 B β h1β hμ hB
    have h2 := ih₂ hn.2 B β h1β hμ hB
    rw [Nat.mul_add]; omega
  | fold o c₀ n e _ ihe =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lg, W]
    have h1 := ihe hn.2 (μ :: B) β h1β hμ fun k => by
      rcases k with _ | k
      · simpa using hμ
      · simpa using hB k
    have : K * (e.lg K μ (μ :: B) + 1) ≤ K * (β * e.W K + β) := Nat.mul_le_mul_left _ (by omega)
    have e1 : β * (1 + K * (e.W K + 1)) = β + K * (β * e.W K + β) := by ring
    omega
  | iter _ _ _ _ _ _ => intro hn; simp [ni] at hn
  | lett e₁ e₂ ih₁ ih₂ =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lg, W]
    have h1 := ih₁ hn.1 B β h1β hμ hB
    have hW := W_pos K e₁
    have hβ' : β ≤ β * e₁.W K := Nat.le_mul_of_pos_right _ hW
    have h2 := ih₂ hn.2 (e₁.lg K μ B :: B) (β * e₁.W K) (h1β.trans hβ') (hμ.trans hβ') fun k => by
      rcases k with _ | k
      · simpa using h1
      · simpa using (hB k).trans hβ'
    calc e₂.lg K μ (e₁.lg K μ B :: B) ≤ β * e₁.W K * e₂.W K := h2
      _ = β * (e₁.W K * e₂.W K) := by ring

theorem lgA_le_WA {K μ : ℕ} : ∀ (e : Ex a b), e.ni = true → ∀ (B : List ℕ) (β : ℕ), 1 ≤ β → μ ≤ β →
    (∀ k, B.getD k μ ≤ β) → e.lgA K μ B ≤ β * e.WA K := by
  intro e
  induction e with
  | c _ | v _ => intro _ B β _ hμ _; simp only [lgA, WA]; omega
  | l k => intro _ B β _ _ hB; simp only [lgA, WA]; have := hB k; omega
  | get A i ih =>
    intro hn B β h1β hμ hB
    simp only [ni] at hn
    simp only [lgA, WA]
    have := ih hn B β h1β hμ hB
    rw [Nat.mul_add]; omega
  | op o e₁ e₂ ih₁ ih₂ =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lgA, WA]
    have h1 := ih₁ hn.1 B β h1β hμ hB
    have h2 := ih₂ hn.2 B β h1β hμ hB
    have h3 := lg_le_W (K := K) (μ := μ) (.op o e₁ e₂) (by simp [ni, hn]) B β h1β hμ hB
    simp only [lg, W] at h3
    have e1 : β * (e₁.W K + e₂.W K + 1 + e₁.WA K + e₂.WA K) =
        β * (e₁.W K + e₂.W K + 1) + β * e₁.WA K + β * e₂.WA K := by ring
    rw [e1]; omega
  | ite d e₁ e₂ ihd ih₁ ih₂ =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lgA, WA]
    have h0 := ihd hn.1.1 B β h1β hμ hB
    have h1 := ih₁ hn.1.2 B β h1β hμ hB
    have h2 := ih₂ hn.2 B β h1β hμ hB
    rw [Nat.mul_add, Nat.mul_add]; omega
  | fold o c₀ n e ihn ihe =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lgA, WA]
    have hB' : ∀ k, (μ :: B).getD k μ ≤ β := fun k => by
      rcases k with _ | k
      · simpa using hμ
      · simpa using hB k
    have h0 := ihn hn.1 B β h1β hμ hB
    have h1 := ihe hn.2 (μ :: B) β h1β hμ hB'
    have h3 := lg_le_W (K := K) (μ := μ) (.fold o c₀ n e) (by simp [ni, hn]) B β h1β hμ hB
    simp only [lg, W] at h3
    have e1 : β * (1 + K * (e.W K + 1) + n.WA K + e.WA K) = β * (1 + K * (e.W K + 1)) + β * n.WA K + β * e.WA K := by
      ring
    rw [e1]; omega
  | iter _ _ _ _ _ _ => intro hn; simp [ni] at hn
  | lett e₁ e₂ ih₁ ih₂ =>
    intro hn B β h1β hμ hB
    simp only [ni, Bool.and_eq_true] at hn
    simp only [lgA, WA]
    have h1 := ih₁ hn.1 B β h1β hμ hB
    have hl := lg_le_W (K := K) (μ := μ) e₁ hn.1 B β h1β hμ hB
    have hW := W_pos K e₁
    have hβ' : β ≤ β * e₁.W K := Nat.le_mul_of_pos_right _ hW
    have h2 := ih₂ hn.2 (e₁.lg K μ B :: B) (β * e₁.W K) (h1β.trans hβ') (hμ.trans hβ') fun k => by
      rcases k with _ | k
      · simpa using hl
      · simpa using (hB k).trans hβ'
    have e1 : β * (e₁.WA K + e₁.W K * e₂.WA K) = β * e₁.WA K + β * e₁.W K * e₂.WA K := by ring
    rw [e1]; omega

/-- `Ok` from the side conditions and the syntactic factor. -/
theorem ok_of_sdW {K μ : ℕ} {e : Ex a b} (hni : e.ni = true) {ρ : List ℤ} {σ : St a b} {Bs : List ℕ}
    (hμ1 : 1 ≤ μ) (hB : ∀ k, Bs.getD k μ ≤ μ) (hK : K ≤ 2 ^ μ) (hsd : e.Sd L K μ ρ σ)
    (hρ : ∀ k, |ρ.getD k 0| ≤ 2 ^ Bs.getD k μ) (hO : (2 : ℤ) ^ (μ * e.WA K) < O) : e.Ok O L K ρ σ :=
  ok_of_sd hK e ρ Bs hsd hρ (lt_of_le_of_lt (two_pow_mono (lgA_le_WA e hni Bs μ hμ1 le_rfl hB)) hO)

/-- The value bound from the side conditions and the syntactic factor. -/
theorem ev_le_W {K μ : ℕ} {e : Ex a b} (hni : e.ni = true) {ρ : List ℤ} {σ : St a b} {Bs : List ℕ}
    (hμ1 : 1 ≤ μ) (hB : ∀ k, Bs.getD k μ ≤ μ) (hK : K ≤ 2 ^ μ) (hsd : e.Sd L K μ ρ σ)
    (hρ : ∀ k, |ρ.getD k 0| ≤ 2 ^ Bs.getD k μ) : |e.ev ρ σ| ≤ 2 ^ (μ * e.W K) :=
  (ev_le hK e ρ Bs hsd hρ).trans (two_pow_mono (lg_le_W e hni Bs μ hμ1 le_rfl hB))

theorem env0 (μ : ℕ) : ∀ k, (([] : List ℤ).getD k 0) = 0 ∧ ([] : List ℕ).getD k μ = μ := fun _ => ⟨rfl, rfl⟩

/-- Locals of a table entry: the index `j ≤ 2^μ`. -/
theorem env1 {μ j : ℕ} (hj : j ≤ 2 ^ μ) : ∀ k, |([(j : ℤ)] : List ℤ).getD k 0| ≤ 2 ^ ([μ] : List ℕ).getD k μ := by
  intro k; rcases k with _ | k
  · simp only [List.getD_cons_zero]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj
  · simp

theorem envB1 (μ : ℕ) : ∀ k, ([μ] : List ℕ).getD k μ ≤ μ := by intro k; rcases k with _ | k <;> simp

theorem envB0 (μ : ℕ) : ∀ k, ([] : List ℕ).getD k μ ≤ μ := by intro k; simp

theorem envZ0 (μ : ℕ) : ∀ k, |([] : List ℤ).getD k 0| ≤ 2 ^ ([] : List ℕ).getD k μ := by intro k; simp

end Ex

end HL

end RM

end RegularSampling
