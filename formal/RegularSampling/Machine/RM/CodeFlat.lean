/-
  M5, layer F2: the flat machine of a compiled structured program realizes its denotation.
  * `iterLim_compile`: the output law of the flat machine from address `0` is the law of `den` followed by the
    halting step;
  * `iterCostLim_compile`: the expected cost (a step costing `width + 1`) is at most the cost of `den` with size
    exponent `1`, plus the cost of the halting step.
  The upper bounds come from the potentials `contV`, `costV` (Park induction); the lower bound for laws from the
  approximants of loops.
-/
import RegularSampling.Machine.RM.CodeSem

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

open Classical in
/-- The kernel of a deterministic step driven by one fair coin. -/
noncomputable def coinKer {σ α : Type} (F : σ → Bool → σ ⊕ α) (s : σ) (z : σ ⊕ α) : ℝ≥0∞ :=
  2⁻¹ * (if F s false = z then 1 else 0) + 2⁻¹ * (if F s true = z then 1 else 0)

theorem tsum_coinKer {σ α : Type} (F : σ → Bool → σ ⊕ α) (s : σ) (h : σ ⊕ α → ℝ≥0∞) :
    ∑' z, coinKer F s z * h z = 2⁻¹ * h (F s false) + 2⁻¹ * h (F s true) := by
  classical
  have e : ∀ (a : σ ⊕ α), ∑' z, (if a = z then (1 : ℝ≥0∞) else 0) * h z = h a := by
    intro a
    rw [tsum_eq_single a]
    · simp
    · intro z hz; simp [Ne.symm hz]
  simp only [coinKer, add_mul, mul_assoc]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  congr 2
  · convert e (F s false) using 3
  · convert e (F s true) using 3

theorem half_add_half (x : ℝ≥0∞) : 2⁻¹ * x + 2⁻¹ * x = x := by
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

variable {r P : ℕ}

/-- The kernel of a program. -/
noncomputable def Prog.kernel (p : Prog r P) : Cfg r P → Cfg r P ⊕ List Bool → ℝ≥0∞ := coinKer p.stepRM

theorem stepRM_eq (p : Prog r P) (c : Cfg r P) (s : Step r P) (h : p.code c.pc = .step s) (b : Bool) :
    p.stepRM c b = .inl ⟨s.next b ((s.op b).final c.cols), (s.op b).apply c.cols⟩ := by
  simp only [Prog.stepRM, h]; rfl

theorem iterLim_kernel (p : Prog r P) (c : Cfg r P) (y : List Bool) :
    iterLim p.kernel c y = 2⁻¹ * Sum.elim (fun c' => iterLim p.kernel c' y) (dl y) (p.stepRM c false) +
      2⁻¹ * Sum.elim (fun c' => iterLim p.kernel c' y) (dl y) (p.stepRM c true) := by
  rw [iterLim_fix, stepOp_eq, Prog.kernel, tsum_coinKer]

namespace Code

open Code

/-- The flat program agrees with the fragment `C` laid out from `a` and exiting to `e`. -/
def Agree (p : Prog r P) (C : Code r) (a e : ℕ) : Prop :=
  ∀ pc, a ≤ pc → pc < a + C.size → p.code (toPc P pc) = instrAt P C a e pc

theorem stepRM_at (p : Prog r P) (C : Code r) (a e pc : ℕ) (h : Agree p C a e) (h1 : a ≤ pc)
    (h2 : pc < a + C.size) (s : Step r P) (hs : instrAt P C a e pc = .step s) (cols : List (Col r)) (b : Bool) :
    p.stepRM ⟨toPc P pc, cols⟩ b = .inl ⟨s.next b ((s.op b).final cols), (s.op b).apply cols⟩ :=
  stepRM_eq p _ s (by rw [h pc h1 h2, hs]) b

/-- **The value potential solves the one-step equation inside a fragment.** -/
theorem step_contV (p : Prog r P) : ∀ (C : Code r) (a e : ℕ) (G : List (Col r) → ℝ≥0∞)
    (W : Cfg r P ⊕ List Bool → ℝ≥0∞), Agree p C a e →
    (∀ q x, a ≤ q → q < a + C.size → W (.inl ⟨toPc P q, x⟩) = contV C a q G x) →
    (∀ x, W (.inl ⟨toPc P e, x⟩) = G x) →
    ∀ pc cols, a ≤ pc → pc < a + C.size →
      2⁻¹ * W (p.stepRM ⟨toPc P pc, cols⟩ false) + 2⁻¹ * W (p.stepRM ⟨toPc P pc, cols⟩ true) =
        contV C a pc G cols
  | op o, a, e, G, W, hag, hin, hex, pc, cols, h1, h2 => by
    simp only [size] at h2
    have hpc : pc = a := by omega
    subst hpc
    rw [stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨fun _ => o, fun _ _ => toPc P e⟩ rfl,
      stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨fun _ => o, fun _ _ => toPc P e⟩ rfl]
    simp only [hex, contV]
    exact half_add_half _
  | rnd o, a, e, G, W, hag, hin, hex, pc, cols, h1, h2 => by
    simp only [size] at h2
    have hpc : pc = a := by omega
    subst hpc
    rw [stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨o, fun _ _ => toPc P e⟩ rfl,
      stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨o, fun _ _ => toPc P e⟩ rfl]
    simp only [hex, contV]
  | seq c₁ c₂, a, e, G, W, hag, hin, hex, pc, cols, h1, h2 => by
    have hs₂ := size_pos c₂
    simp only [size] at h2 hin
    by_cases hpc : pc < a + c₁.size
    · rw [contV, if_pos hpc]
      refine step_contV p c₁ a (a + c₁.size) _ W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) (fun x => ?_)
        pc cols h1 hpc
      · rw [hag q hq1 (by simp only [size]; omega), instrAt, if_pos hq2]
      · rw [hin q x hq1 (by omega), contV, if_pos hq2]
      · rw [hin _ x (by omega) (by omega), contV, if_neg (lt_irrefl _)]
    · rw [contV, if_neg hpc]
      refine step_contV p c₂ (a + c₁.size) e G W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) hex
        pc cols (by omega) (by omega)
      · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega)]
      · rw [hin q x (by omega) (by omega), contV, if_neg (by omega)]
  | ite t acc c₁ c₂, a, e, G, W, hag, hin, hex, pc, cols, h1, h2 => by
    simp only [size] at h2 hin
    by_cases hpa : pc = a
    · subst hpa
      have hs : instrAt P (ite t acc c₁ c₂) pc e pc = .step ⟨fun _ => t, fun _ q =>
          if acc q then toPc P (pc + 1) else toPc P (pc + 1 + c₁.size)⟩ := by rw [instrAt, if_pos rfl]
      rw [stepRM_at p _ pc e pc hag le_rfl (by simp only [size]; omega) _ hs,
        stepRM_at p _ pc e pc hag le_rfl (by simp only [size]; omega) _ hs]
      simp only
      rw [half_add_half, contV, if_pos rfl]
      have hc1 := size_pos c₁
      have hc2 := size_pos c₂
      split_ifs with hacc
      · rw [hin (pc + 1) _ (by omega) (by omega), contV, if_neg (by omega), if_pos (by omega)]
      · rw [hin (pc + 1 + c₁.size) _ (by omega) (by omega), contV, if_neg (by omega), if_neg (by omega)]
    · by_cases hpc : pc < a + 1 + c₁.size
      · rw [contV, if_neg hpa, if_pos hpc]
        refine step_contV p c₁ (a + 1) e G W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) hex
          pc cols (by omega) hpc
        · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_pos hq2]
        · rw [hin q x (by omega) (by omega), contV, if_neg (by omega), if_pos hq2]
      · rw [contV, if_neg hpa, if_neg hpc]
        refine step_contV p c₂ (a + 1 + c₁.size) e G W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) hex
          pc cols (by omega) (by omega)
        · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_neg (by omega)]
        · rw [hin q x (by omega) (by omega), contV, if_neg (by omega), if_neg (by omega)]
  | loop pre t acc c, a, e, G, W, hag, hin, hex, pc, cols, h1, h2 => by
    have hp := size_pos pre
    have hc := size_pos c
    simp only [size] at h2 hin
    by_cases hpre : pc < a + pre.size
    · rw [contV, if_pos hpre]
      refine step_contV p pre a (a + pre.size) _ W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) (fun x => ?_)
        pc cols h1 hpre
      · rw [hag q hq1 (by simp only [size]; omega), instrAt, if_pos hq2]
      · rw [hin q x hq1 (by omega), contV, if_pos hq2]
      · rw [hin _ x (by omega) (by omega), contV, if_neg (lt_irrefl _), if_pos rfl]
    · by_cases htest : pc = a + pre.size
      · subst htest
        have hs : instrAt P (loop pre t acc c) a e (a + pre.size) = .step ⟨fun _ => t, fun _ q =>
            if acc q then toPc P (a + pre.size + 1) else toPc P e⟩ := by
          rw [instrAt, if_neg (lt_irrefl _), if_pos rfl]
        rw [stepRM_at p _ a e _ hag h1 (by simp only [size]; omega) _ hs,
          stepRM_at p _ a e _ hag h1 (by simp only [size]; omega) _ hs]
        simp only
        rw [half_add_half, contV, if_neg (lt_irrefl _), if_pos rfl]
        split_ifs with hacc
        · rw [hin (a + pre.size + 1) _ (by omega) (by omega), contV, if_neg (by omega), if_neg (by omega)]
        · rw [hex]
      · rw [contV, if_neg hpre, if_neg htest]
        refine step_contV p c (a + pre.size + 1) a _ W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_)
          (fun x => ?_) pc cols (by omega) (by omega)
        · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_neg (by omega)]
        · rw [hin q x (by omega) (by omega), contV, if_neg (by omega), if_neg (by omega)]
        · rw [hin a x le_rfl (by omega), contV, if_pos (by omega)]
          exact (loopV pre t acc c a G x).symm

/-- **The cost potential is a super-solution of the one-step cost equation inside a fragment.** -/
theorem step_costV (p : Prog r P) : ∀ (C : Code r) (a e : ℕ) (H : List (Col r) → ℝ≥0∞)
    (W : Cfg r P ⊕ List Bool → ℝ≥0∞), Agree p C a e →
    (∀ q x, a ≤ q → q < a + C.size → W (.inl ⟨toPc P q, x⟩) = costV C a q H x) →
    (∀ x, W (.inl ⟨toPc P e, x⟩) = H x) →
    ∀ pc cols, a ≤ pc → pc < a + C.size →
      (cols.length + 1 : ℝ≥0∞) + (2⁻¹ * W (p.stepRM ⟨toPc P pc, cols⟩ false) +
        2⁻¹ * W (p.stepRM ⟨toPc P pc, cols⟩ true)) ≤ costV C a pc H cols
  | op o, a, e, H, W, hag, hin, hex, pc, cols, h1, h2 => by
    simp only [size] at h2
    have hpc : pc = a := by omega
    subst hpc
    rw [stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨fun _ => o, fun _ _ => toPc P e⟩ rfl,
      stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨fun _ => o, fun _ _ => toPc P e⟩ rfl]
    simp only [hex, costV]
    rw [half_add_half]
  | rnd o, a, e, H, W, hag, hin, hex, pc, cols, h1, h2 => by
    simp only [size] at h2
    have hpc : pc = a := by omega
    subst hpc
    rw [stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨o, fun _ _ => toPc P e⟩ rfl,
      stepRM_at p _ pc e pc hag h1 (by simp [size]) ⟨o, fun _ _ => toPc P e⟩ rfl]
    simp only [hex, costV]
    gcongr
    norm_num
  | seq c₁ c₂, a, e, H, W, hag, hin, hex, pc, cols, h1, h2 => by
    have hs₂ := size_pos c₂
    simp only [size] at h2 hin
    by_cases hpc : pc < a + c₁.size
    · rw [costV, if_pos hpc]
      refine step_costV p c₁ a (a + c₁.size) _ W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) (fun x => ?_)
        pc cols h1 hpc
      · rw [hag q hq1 (by simp only [size]; omega), instrAt, if_pos hq2]
      · rw [hin q x hq1 (by omega), costV, if_pos hq2]
      · rw [hin _ x (by omega) (by omega), costV, if_neg (lt_irrefl _)]
    · rw [costV, if_neg hpc]
      refine step_costV p c₂ (a + c₁.size) e H W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) hex
        pc cols (by omega) (by omega)
      · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega)]
      · rw [hin q x (by omega) (by omega), costV, if_neg (by omega)]
  | ite t acc c₁ c₂, a, e, H, W, hag, hin, hex, pc, cols, h1, h2 => by
    simp only [size] at h2 hin
    by_cases hpa : pc = a
    · subst hpa
      have hs : instrAt P (ite t acc c₁ c₂) pc e pc = .step ⟨fun _ => t, fun _ q =>
          if acc q then toPc P (pc + 1) else toPc P (pc + 1 + c₁.size)⟩ := by rw [instrAt, if_pos rfl]
      rw [stepRM_at p _ pc e pc hag le_rfl (by simp only [size]; omega) _ hs,
        stepRM_at p _ pc e pc hag le_rfl (by simp only [size]; omega) _ hs]
      simp only
      rw [half_add_half, costV, if_pos rfl]
      have hc1 := size_pos c₁
      have hc2 := size_pos c₂
      split_ifs with hacc
      · rw [hin (pc + 1) _ (by omega) (by omega), costV, if_neg (by omega), if_pos (by omega)]
      · rw [hin (pc + 1 + c₁.size) _ (by omega) (by omega), costV, if_neg (by omega), if_neg (by omega)]
    · by_cases hpc : pc < a + 1 + c₁.size
      · rw [costV, if_neg hpa, if_pos hpc]
        refine step_costV p c₁ (a + 1) e H W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) hex
          pc cols (by omega) hpc
        · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_pos hq2]
        · rw [hin q x (by omega) (by omega), costV, if_neg (by omega), if_pos hq2]
      · rw [costV, if_neg hpa, if_neg hpc]
        refine step_costV p c₂ (a + 1 + c₁.size) e H W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) hex
          pc cols (by omega) (by omega)
        · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_neg (by omega)]
        · rw [hin q x (by omega) (by omega), costV, if_neg (by omega), if_neg (by omega)]
  | loop pre t acc c, a, e, H, W, hag, hin, hex, pc, cols, h1, h2 => by
    have hp := size_pos pre
    have hc := size_pos c
    simp only [size] at h2 hin
    by_cases hpre : pc < a + pre.size
    · rw [costV, if_pos hpre]
      refine step_costV p pre a (a + pre.size) _ W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_) (fun x => ?_)
        pc cols h1 hpre
      · rw [hag q hq1 (by simp only [size]; omega), instrAt, if_pos hq2]
      · rw [hin q x hq1 (by omega), costV, if_pos hq2]
      · rw [hin _ x (by omega) (by omega), costV, if_neg (lt_irrefl _), if_pos rfl]
    · by_cases htest : pc = a + pre.size
      · subst htest
        have hs : instrAt P (loop pre t acc c) a e (a + pre.size) = .step ⟨fun _ => t, fun _ q =>
            if acc q then toPc P (a + pre.size + 1) else toPc P e⟩ := by
          rw [instrAt, if_neg (lt_irrefl _), if_pos rfl]
        rw [stepRM_at p _ a e _ hag h1 (by simp only [size]; omega) _ hs,
          stepRM_at p _ a e _ hag h1 (by simp only [size]; omega) _ hs]
        simp only
        rw [half_add_half, costV, if_neg (lt_irrefl _), if_pos rfl]
        split_ifs with hacc
        · rw [hin (a + pre.size + 1) _ (by omega) (by omega), costV, if_neg (by omega), if_neg (by omega)]
        · rw [hex]
      · rw [costV, if_neg hpre, if_neg htest]
        refine step_costV p c (a + pre.size + 1) a _ W (fun q hq1 hq2 => ?_) (fun q x hq1 hq2 => ?_)
          (fun x => ?_) pc cols (by omega) (by omega)
        · rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_neg (by omega)]
        · rw [hin q x (by omega) (by omega), costV, if_neg (by omega), if_neg (by omega)]
        · rw [hin a x le_rfl (by omega), costV, if_pos (by omega)]
          exact (loopC pre t acc c a H x).symm

/-- **Lower bound**: the flat machine reaches every exit at least as likely as the denotation says. -/
theorem le_iterLim (p : Prog r P) (y : List Bool) : ∀ (C : Code r) (a e : ℕ) (G : List (Col r) → ℝ≥0∞),
    Agree p C a e → (∀ x, G x ≤ iterLim p.kernel ⟨toPc P e, x⟩ y) →
    ∀ cols, ∑' x, (C.den cols).dist x * G x ≤ iterLim p.kernel ⟨toPc P a, cols⟩ y
  | op o, a, e, G, hag, hG, cols => by
    rw [tsum_den_op, iterLim_kernel,
      stepRM_at p _ a e a hag le_rfl (by simp [size]) ⟨fun _ => o, fun _ _ => toPc P e⟩ rfl,
      stepRM_at p _ a e a hag le_rfl (by simp [size]) ⟨fun _ => o, fun _ _ => toPc P e⟩ rfl]
    simp only [Sum.elim_inl]
    rw [half_add_half]
    exact hG _
  | rnd o, a, e, G, hag, hG, cols => by
    rw [tsum_den_rnd, iterLim_kernel,
      stepRM_at p _ a e a hag le_rfl (by simp [size]) ⟨o, fun _ _ => toPc P e⟩ rfl,
      stepRM_at p _ a e a hag le_rfl (by simp [size]) ⟨o, fun _ _ => toPc P e⟩ rfl]
    simp only [Sum.elim_inl]
    gcongr <;> exact hG _
  | seq c₁ c₂, a, e, G, hag, hG, cols => by
    have hs₂ := size_pos c₂
    rw [tsum_den_seq]
    refine le_iterLim p y c₁ a (a + c₁.size) _ (fun q hq1 hq2 => ?_) (fun x => ?_) cols
    · rw [hag q hq1 (by simp only [size]; omega), instrAt, if_pos hq2]
    · refine le_iterLim p y c₂ (a + c₁.size) e G (fun q hq1 hq2 => ?_) hG x
      rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega)]
  | ite t acc c₁ c₂, a, e, G, hag, hG, cols => by
    have hs : instrAt P (ite t acc c₁ c₂) a e a = .step ⟨fun _ => t, fun _ q =>
        if acc q then toPc P (a + 1) else toPc P (a + 1 + c₁.size)⟩ := by rw [instrAt, if_pos rfl]
    rw [tsum_den_ite, iterLim_kernel, stepRM_at p _ a e a hag le_rfl (by simp only [size]; omega) _ hs,
      stepRM_at p _ a e a hag le_rfl (by simp only [size]; omega) _ hs]
    simp only [Sum.elim_inl]
    rw [half_add_half]
    split_ifs with hacc
    · refine le_iterLim p y c₁ (a + 1) e G (fun q hq1 hq2 => ?_) hG _
      rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_pos hq2]
    · refine le_iterLim p y c₂ (a + 1 + c₁.size) e G (fun q hq1 hq2 => ?_) hG _
      rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_neg (by omega)]
  | loop pre t acc c, a, e, G, hag, hG, cols => by
    have hp := size_pos pre
    have hc := size_pos c
    have hs : instrAt P (loop pre t acc c) a e (a + pre.size) = .step ⟨fun _ => t, fun _ q =>
        if acc q then toPc P (a + pre.size + 1) else toPc P e⟩ := by
      rw [instrAt, if_neg (lt_irrefl _), if_pos rfl]
    have hagp : Agree p pre a (a + pre.size) := fun q hq1 hq2 => by
      rw [hag q hq1 (by simp only [size]; omega), instrAt, if_pos hq2]
    have hagc : Agree p c (a + pre.size + 1) a := fun q hq1 hq2 => by
      rw [hag q (by omega) (by simp only [size]; omega), instrAt, if_neg (by omega), if_neg (by omega)]
    have key : ∀ N cols, ∑' x, iterDistAux (fun s z => (loopBody pre t acc c s).dist z) N cols x * G x ≤
        iterLim p.kernel ⟨toPc P a, cols⟩ y := by
      intro N
      induction N with
      | zero => intro cols; simp [iterDistAux]
      | succ N ih =>
        intro cols
        simp only [iterDistAux_succ]
        rw [tsum_loopStep]
        refine le_iterLim p y pre a (a + pre.size) _ hagp (fun x' => ?_) cols
        rw [iterLim_kernel, stepRM_at p _ a e _ hag (by omega) (by simp only [size]; omega) _ hs,
          stepRM_at p _ a e _ hag (by omega) (by simp only [size]; omega) _ hs]
        simp only [Sum.elim_inl]
        rw [half_add_half]
        split_ifs with hacc
        · exact le_iterLim p y c (a + pre.size + 1) a _ hagc (fun x => ih x) _
        · exact hG _
    have hd : ∀ x, ((loop pre t acc c).den cols).dist x =
        ⨆ N, iterDistAux (fun s z => (loopBody pre t acc c s).dist z) N cols x := by
      intro x; rw [den_loop, dist_iter]
    simp_rw [hd, ENNReal.iSup_mul]
    rw [tsum_iSup_of_monotone]
    · exact iSup_le fun N => key N cols
    · intro x N M hNM
      exact mul_le_mul_left (iterDistAux_monotone _ cols x hNM) _

theorem toPc_val (q : Fin (2 ^ P)) : toPc P q.val = q := by
  ext; simp [toPc, Nat.mod_eq_of_lt q.isLt]

theorem toPc_val_of_lt {n : ℕ} (h : n < 2 ^ P) : (toPc P n).val = n := by
  simp [toPc, Nat.mod_eq_of_lt h]

theorem agree_compile (C : Code r) (o : Fin r) (hP : C.size < 2 ^ P) : Agree (C.compile o P) C 0 C.size := by
  intro pc _ h2
  simp only [compile, toPc_val_of_lt (show pc < 2 ^ P by omega)]
  rw [if_pos (by omega)]

theorem stepRM_halt (C : Code r) (o : Fin r) (c : Cfg r P) (h : ¬ c.pc.val < C.size) (b : Bool) :
    (C.compile o P).stepRM c b = .inr (c.cols.map (· o)) := by
  simp only [Prog.stepRM, compile, if_neg h]

/-- **The flat machine realizes the denotation (laws).** -/
theorem iterLim_compile (C : Code r) (o : Fin r) (hP : C.size < 2 ^ P) (cols : List (Col r)) (y : List Bool) :
    iterLim (C.compile o P).kernel ⟨toPc P 0, cols⟩ y = ∑' x, (C.den cols).dist x * dl y (x.map (· o)) := by
  have hag := agree_compile (P := P) C o hP
  have h0 : (toPc P 0).val = 0 := toPc_val_of_lt (by positivity)
  have hS : (toPc P C.size).val = C.size := toPc_val_of_lt hP
  apply le_antisymm
  · refine (iterLim_le_of_super _ (fun c y' => if c.pc.val < C.size then
        contV C 0 c.pc.val (fun x' => dl y' (x'.map (· o))) c.cols else dl y' (c.cols.map (· o)))
      (fun c y' => ?_) _ y).trans ?_
    · rw [stepOp_eq, Prog.kernel, tsum_coinKer]
      by_cases hq : c.pc.val < C.size
      · rw [if_pos hq]
        obtain ⟨pc, cl⟩ := c
        have := step_contV (C.compile o P) C 0 C.size (fun x' => dl y' (x'.map (· o)))
          (Sum.elim (fun s' => if s'.pc.val < C.size then contV C 0 s'.pc.val (fun x' => dl y' (x'.map (· o))) s'.cols
            else dl y' (s'.cols.map (· o))) (dl y')) hag
          (fun q x hq1 hq2 => by
            simp only [Sum.elim_inl, toPc_val_of_lt (show q < 2 ^ P by omega)]; rw [if_pos (by omega)])
          (fun x => by simp only [Sum.elim_inl, hS, lt_irrefl, if_false]) pc.val cl (Nat.zero_le _) (by simpa using hq)
        rw [toPc_val] at this
        exact this.le
      · rw [if_neg hq, stepRM_halt C o c hq, stepRM_halt C o c hq]
        simp only [Sum.elim_inr]
        rw [half_add_half]
    · simp only [h0, if_pos (size_pos C)]
      rw [contV_entry]
  · refine le_iterLim (C.compile o P) y C 0 C.size _ hag (fun x => ?_) cols
    rw [iterLim_kernel, stepRM_halt C o _ (by simp [hS]), stepRM_halt C o _ (by simp [hS])]
    simp only [Sum.elim_inr]
    rw [half_add_half]

/-- **The flat machine realizes the denotation (costs)**: a step costs the width plus one. -/
theorem iterCostLim_compile (C : Code r) (o : Fin r) (hP : C.size < 2 ^ P) (cols : List (Col r)) :
    iterCostLim (C.compile o P).kernel (fun c => (c.cols.length + 1 : ℝ≥0∞)) ⟨toPc P 0, cols⟩ ≤
      (C.den cols).cost 1 + ∑' x, (C.den cols).dist x * (x.length + 1 : ℝ≥0∞) := by
  have hag := agree_compile (P := P) C o hP
  have h0 : (toPc P 0).val = 0 := toPc_val_of_lt (by positivity)
  have hS : (toPc P C.size).val = C.size := toPc_val_of_lt hP
  refine (iterCost_le_of_super _ _ (fun c => if c.pc.val < C.size then
      costV C 0 c.pc.val (fun x => (x.length + 1 : ℝ≥0∞)) c.cols else (c.cols.length + 1 : ℝ≥0∞))
    (fun c => ?_) _).trans ?_
  · rw [costOp, Prog.kernel, tsum_coinKer]
    by_cases hq : c.pc.val < C.size
    · rw [if_pos hq]
      obtain ⟨pc, cl⟩ := c
      have := step_costV (C.compile o P) C 0 C.size (fun x => (x.length + 1 : ℝ≥0∞))
        (Sum.elim (fun s' => if s'.pc.val < C.size then costV C 0 s'.pc.val (fun x => (x.length + 1 : ℝ≥0∞))
          s'.cols else (s'.cols.length + 1 : ℝ≥0∞)) (fun _ => 0)) hag
        (fun q x hq1 hq2 => by
          simp only [Sum.elim_inl, toPc_val_of_lt (show q < 2 ^ P by omega)]; rw [if_pos (by omega)])
        (fun x => by simp only [Sum.elim_inl, hS, lt_irrefl, if_false]) pc.val cl (Nat.zero_le _) (by simpa using hq)
      rw [toPc_val] at this
      exact this
    · rw [if_neg hq, stepRM_halt C o c hq, stepRM_halt C o c hq]
      simp
  · simp only [h0, if_pos (size_pos C)]
    rw [costV_entry]

end Code

end RM

end RegularSampling
