/-
  M5, layer F4: arithmetic at level 0 (registers as natural numbers): width bounds, and multiplication as a
  collapsed operation.
-/
import RegularSampling.Machine.RM.Level0
import RegularSampling.Machine.RM.Loop

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

variable {r : ℕ}

/-- Level-0 abstract programs. -/
abbrev A0 (r : ℕ) := ACode (regs (r := r)) NF

/-! ### Widths -/

theorem size_le_wd (v : Regs r) (i : Fin r) : Nat.size (v i) ≤ wd v :=
  Finset.le_sup (f := fun i => Nat.size (v i)) (Finset.mem_univ i)

theorem wd_le_of (v : Regs r) (W : ℕ) (h : ∀ i, Nat.size (v i) ≤ W) : wd v ≤ W := Finset.sup_le fun i _ => h i

theorem wd_update_le (v : Regs r) (k : Fin r) (x : ℕ) : wd (Function.update v k x) ≤ max (wd v) (Nat.size x) := by
  refine wd_le_of _ _ fun i => ?_
  by_cases h : i = k
  · subst h; simp
  · simp only [Function.update_of_ne h]; exact le_max_of_le_left (size_le_wd v i)

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.size x ≤ Nat.size y := Nat.size_le_size h

theorem size_lt_pow {x W : ℕ} (h : x < 2 ^ W) : Nat.size x ≤ W := Nat.size_le.mpr h

theorem lt_pow_size (x : ℕ) : x < 2 ^ Nat.size x := Nat.lt_size_self x

/-- The cost bound of one step at width at most `W`. -/
def skW (W : ℕ) : ℕ := (W + 1) + 4 * (W + 2) ^ 2

theorem stepK_le {v : Regs r} {W : ℕ} (h : wd v ≤ W) : stepK v ≤ skW W := by
  unfold stepK skW
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 2
  omega

theorem testK_le {v : Regs r} {W : ℕ} (h : wd v ≤ W) : testK v ≤ skW W := by
  unfold testK skW; nlinarith

theorem coinK_le {v : Regs r} {W : ℕ} (h : wd v ≤ W) : coinK v ≤ skW W + 1 := by
  unfold coinK; have := stepK_le h; omega

theorem skW_mono {W W' : ℕ} (h : W ≤ W') : skW W ≤ skW W' := by
  unfold skW
  have := Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 2
  omega

/-! ### Basic level-0 programs -/

/-- `R_k := R_i`. -/
def cpA (i k : Fin r) : A0 r := .op _ stepK (copyI i k)
/-- `R_k := 0`. -/
def zeA (k : Fin r) : A0 r := .op _ stepK (zeroI k)
/-- `R_k := R_i + R_j`. -/
def addA (i j k : Fin r) : A0 r := .op _ stepK (addI i j k)
/-- `R_k := 2 R_k + b`. -/
def shlA (k : Fin r) (b : Bool) : A0 r := .op _ stepK (shlI k b)
/-- `R_k := R_k / 2`. -/
def shrA (k : Fin r) : A0 r := .op _ stepK (shrI k)
/-- `R_k := R_i − R_j`. -/
def subA (i j k : Fin r) : A0 r := .op _ stepK (subI i j k)

theorem wd_le_size_of_le (v : Regs r) (M : ℕ) (h : ∀ l, v l ≤ M) : wd v ≤ Nat.size M :=
  wd_le_of v _ fun l => size_le_of_le (h l)

theorem le_of_size_le {x W : ℕ} (h : Nat.size x ≤ W) : x < 2 ^ W :=
  lt_of_lt_of_le (lt_pow_size x) (Nat.pow_le_pow_right (by norm_num) h)

/-! ### Multiplication -/

section Mul

variable (i j k a b : Fin r)

/-- One round of shift-and-add multiplication. -/
def mulStep (v : Regs r) : Regs r :=
  let v₁ := if v b % 2 = 1 then Function.update v k (v k + v a) else v
  let v₂ := Function.update v₁ a (2 * v₁ a)
  Function.update v₂ b (v₂ b / 2)

variable {i j k a b}

/-- The body of the multiplication loop. -/
def mulBody : A0 r :=
  .seq (.ite (fun v => decide (v b % 2 = 1)) testK (oddT b) (addA k a k) (cpA k k)) (.seq (shlA a false) (shrA b))

theorem mulBody_det (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) (M : ℕ) :
    DetA (mulBody (r := r) (a := a) (b := b) (k := k)) (mulStep k a b) fun v =>
      if (∀ l, v l ≤ M) then (4 * skW (Nat.size (3 * M)) : ℝ≥0∞) else ⊤ := by
  have h := (DetA.ite _ testK (oddT b) (DetA.op _ stepK (addI k a k)) (DetA.op _ stepK (copyI k k))).seq
    ((DetA.op _ stepK (shlI a false)).seq (DetA.op _ stepK (shrI b)))
  refine h.congr (fun v => ?_) (fun v => ?_)
  · simp only [mulStep, decide_eq_true_eq, Bool.toNat_false, add_zero]
    split_ifs <;> simp
  · by_cases hM : ∀ l, v l ≤ M
    · rw [if_pos hM]
      set W := Nat.size (3 * M)
      have hv : wd v ≤ W := (wd_le_size_of_le v M hM).trans (size_le_of_le (by omega))
      have hv₁ : ∀ x ≤ 3 * M, wd (Function.update v k x) ≤ W := fun x hx =>
        (wd_update_le _ _ _).trans (max_le hv (size_le_of_le hx))
      have hk1 : v k + v a ≤ 3 * M := by have := hM k; have := hM a; omega
      have e1 : (testK v : ℝ≥0∞) ≤ skW W := by exact_mod_cast testK_le hv
      have e2 : (stepK v : ℝ≥0∞) ≤ skW W := by exact_mod_cast stepK_le hv
      by_cases hodd : v b % 2 = 1
      · simp only [hodd, decide_true, if_true]
        have h₁ := hv₁ _ hk1
        have e3 : (stepK (Function.update v k (v k + v a)) : ℝ≥0∞) ≤ skW W := by exact_mod_cast stepK_le h₁
        have h₂ : wd (Function.update (Function.update v k (v k + v a)) a
            (2 * Function.update v k (v k + v a) a + false.toNat)) ≤ W := by
          refine (wd_update_le _ _ _).trans (max_le h₁ (size_le_of_le ?_))
          rw [Function.update_of_ne (Ne.symm hka)]; have := hM a; simp; omega
        have e4 : (stepK (Function.update (Function.update v k (v k + v a)) a
            (2 * Function.update v k (v k + v a) a + false.toNat)) : ℝ≥0∞) ≤ skW W := by
          exact_mod_cast stepK_le h₂
        calc (testK v : ℝ≥0∞) + stepK v + ((stepK (Function.update v k (v k + v a)) : ℝ≥0∞) +
              stepK (Function.update (Function.update v k (v k + v a)) a
                (2 * Function.update v k (v k + v a) a + false.toNat)))
            ≤ skW W + skW W + (skW W + skW W) := by gcongr
          _ = 4 * skW W := by ring
      · simp only [hodd, decide_false, Bool.false_eq_true, if_false]
        have h₁ := hv₁ (v k) (by have := hM k; omega)
        have e3 : (stepK (Function.update v k (v k)) : ℝ≥0∞) ≤ skW W := by exact_mod_cast stepK_le h₁
        have h₂ : wd (Function.update (Function.update v k (v k)) a
            (2 * Function.update v k (v k) a + false.toNat)) ≤ W := by
          refine (wd_update_le _ _ _).trans (max_le h₁ (size_le_of_le ?_))
          rw [Function.update_of_ne (Ne.symm hka)]; have := hM a; simp; omega
        have e4 : (stepK (Function.update (Function.update v k (v k)) a
            (2 * Function.update v k (v k) a + false.toNat)) : ℝ≥0∞) ≤ skW W := by
          exact_mod_cast stepK_le h₂
        calc (testK v : ℝ≥0∞) + stepK v + ((stepK (Function.update v k (v k)) : ℝ≥0∞) +
              stepK (Function.update (Function.update v k (v k)) a
                (2 * Function.update v k (v k) a + false.toNat)))
            ≤ skW W + skW W + (skW W + skW W) := by gcongr
          _ = 4 * skW W := by ring
    · rw [if_neg hM]; exact le_top

theorem size_half_lt {x : ℕ} (hx : 0 < x) : Nat.size (x / 2) < Nat.size x := by
  have h1 := lt_pow_size x
  have h2 : 0 < Nat.size x := Nat.size_pos.mpr hx
  have : x / 2 < 2 ^ (Nat.size x - 1) := by
    have : 2 ^ Nat.size x = 2 * 2 ^ (Nat.size x - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := size_lt_pow this
  omega

/-- The loop invariant of multiplication from the state `v₀` at loop entry. -/
def MulInv (k a b : Fin r) (v₀ v : Regs r) : Prop :=
  v k + v a * v b = v₀ k + v₀ a * v₀ b ∧ v b ≤ v₀ b ∧ (1 ≤ v b → v a ≤ v₀ k + v₀ a * v₀ b) ∧
    v a ≤ max (2 * (v₀ k + v₀ a * v₀ b)) (v₀ a) ∧ ∀ l, l ≠ k → l ≠ a → l ≠ b → v l = v₀ l

theorem mulInv_step (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) (v₀ v : Regs r) (hv : MulInv k a b v₀ v)
    (hb : v b ≠ 0) : MulInv k a b v₀ (mulStep k a b v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  have hb' : 1 ≤ v b := Nat.one_le_iff_ne_zero.mpr hb
  have hA := h3 hb'
  have hdiv := Nat.div_add_mod (v b) 2
  have hmod := Nat.mod_lt (v b) (show 0 < 2 by norm_num)
  unfold mulStep
  by_cases hodd : v b % 2 = 1
  · simp only [hodd, if_true]
    refine ⟨?_, ?_, ?_, ?_, fun l hk ha hbl => ?_⟩
    · simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false]
      rw [← h1]; nlinarith
    · simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false]; omega
    · intro h
      simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false] at h ⊢
      have : 2 ≤ v b := by omega
      nlinarith
    · simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false]
      omega
    · simp only [Function.update_apply, hk, ha, hbl, if_false]; exact h5 l hk ha hbl
  · simp only [hodd, if_false]
    have h0 : v b % 2 = 0 := by omega
    refine ⟨?_, ?_, ?_, ?_, fun l hk ha hbl => ?_⟩
    · simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false]
      rw [← h1]; nlinarith
    · simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false]; omega
    · intro h
      simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false] at h ⊢
      have : 2 ≤ v b := by omega
      nlinarith
    · simp only [Function.update_apply, hab, hka, hkb, hab.symm, hka.symm, hkb.symm, if_true, if_false]
      omega
    · simp only [Function.update_apply, ha, hbl, if_false]; exact h5 l hk ha hbl

/-- The multiplication loop. -/
def mulLoop : A0 r := .loop (fun v => !decide (v b = 0)) testK (zeroT b).not (mulBody (k := k) (a := a) (b := b))

theorem mulRank (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) :
    ∀ v : Regs r, (!decide (v b = 0)) = true → Nat.size (mulStep k a b v b) < Nat.size (v b) := by
  intro v hv
  have : mulStep k a b v b = v b / 2 := by
    unfold mulStep; split_ifs <;> simp [Function.update_apply, hab.symm, hkb.symm]
  rw [this]
  exact size_half_lt (Nat.pos_of_ne_zero (by simpa using hv))

/-- `R_k := R_i · R_j`, using scratch registers `a`, `b` (cleared at the end). -/
def mulA (i j k a b : Fin r) : A0 r :=
  .seq (cpA i a) (.seq (cpA j b) (.seq (zeA k) (.seq (mulLoop (k := k) (a := a) (b := b)) (.seq (zeA a) (zeA b)))))

/-- The cost bound of multiplication at width `W`. -/
def mulK (W : ℕ) : ℕ := (8 * W + 13) * skW (2 * W + 5)

theorem wd_lt (v : Regs r) (l : Fin r) : v l < 2 ^ wd v := le_of_size_le (size_le_wd v l)

theorem mul_det (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    DetA (mulA i j k a b) (fun v => Function.update (Function.update (Function.update v k (v i * v j)) a 0) b 0)
      fun v => (mulK (wd v) : ℝ≥0∞) := by
  -- the loop, for every bound `M` on the register values
  have hloop : ∀ M, DetA (mulLoop (k := k) (a := a) (b := b))
      (loopFin (fun v => !decide (v b = 0)) (mulStep k a b) (fun v => Nat.size (v b)) (mulRank hka hkb hab))
      (loopCost (fun v => !decide (v b = 0)) (mulStep k a b) (fun v => Nat.size (v b)) (mulRank hka hkb hab)
        (fun v => (testK v : ℝ≥0∞))
        (fun v => if (∀ l, v l ≤ M) then (4 * skW (Nat.size (3 * M)) : ℝ≥0∞) else ⊤)) := fun M =>
    DetA.while' _ testK (zeroT b).not (mulBody_det hka hkb hab M) _ (mulRank hka hkb hab)
  intro v
  set M := 2 * (v i * v j) + v i + v j + Finset.univ.sup v with hMdef
  have hD := ((DetA.op _ stepK (copyI i a)).seq ((DetA.op _ stepK (copyI j b)).seq ((DetA.op _ stepK (zeroI k)).seq
    ((hloop M).seq ((DetA.op _ stepK (zeroI a)).seq (DetA.op _ stepK (zeroI b))))))) v
  dsimp only at hD
  set v₃ := Function.update (Function.update (Function.update v a (v i)) b (Function.update v a (v i) j)) k 0
    with hv₃
  have e3k : v₃ k = 0 := by simp [hv₃]
  have e3a : v₃ a = v i := by simp [hv₃, Function.update_apply, hka.symm, hab]
  have e3b : v₃ b = v j := by simp [hv₃, Function.update_apply, hkb.symm, haj.symm]
  have e3l : ∀ l, l ≠ k → l ≠ a → l ≠ b → v₃ l = v l := by
    intro l h1 h2 h3; simp [hv₃, Function.update_apply, h1, h2, h3]
  obtain ⟨L, hL⟩ : ∃ L, L = loopFin (fun w : Regs r => !decide (w b = 0)) (mulStep k a b)
      (fun w : Regs r => Nat.size (w b)) (mulRank hka hkb hab) v₃ := ⟨_, rfl⟩
  have hinv0 : MulInv k a b v₃ v₃ := ⟨rfl, le_rfl, fun _ => by rw [e3k, e3a, e3b]; nlinarith,
    by rw [e3k]; exact le_max_right _ _, fun _ _ _ _ => rfl⟩
  obtain ⟨hLinv, hLt⟩ := loopFin_inv (fun w : Regs r => !decide (w b = 0)) (mulStep k a b)
    (fun w : Regs r => Nat.size (w b)) (mulRank hka hkb hab) (MulInv k a b v₃)
    (fun w hw ht => mulInv_step hka hkb hab v₃ w hw (by simpa using ht)) v₃ hinv0
  rw [← hL] at hLinv hLt
  rw [← hL] at hD
  have hLb : L b = 0 := by simpa using hLt
  have hLk : L k = v i * v j := by
    have := hLinv.1; rw [hLb, e3k, e3a, e3b] at this; simpa using this
  have hbound : ∀ w, MulInv k a b v₃ w → ∀ l, w l ≤ M := by
    intro w hw l
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    rw [e3k, e3a, e3b, zero_add] at h1 h3 h4
    rw [e3b] at h2
    have hsup : ∀ l, v l ≤ Finset.univ.sup v := fun l => Finset.le_sup (f := v) (Finset.mem_univ l)
    by_cases hlk : l = k
    · subst hlk; have : w l ≤ v i * v j := by rw [← h1]; omega
      omega
    · by_cases hla : l = a
      · subst hla; have := le_max_iff.mp (le_refl (max (2 * (v i * v j)) (v i)))
        rcases le_max_iff.mp h4 with h | h <;> omega
      · by_cases hlb : l = b
        · subst hlb; omega
        · rw [h5 l hlk hla hlb, e3l l hlk hla hlb]; have := hsup l; omega
  refine ⟨?_, ?_⟩
  · have hF : (Function.update (Function.update L a 0) b 0) =
        Function.update (Function.update (Function.update v k (v i * v j)) a 0) b 0 := by
      funext l
      by_cases hlb : l = b
      · subst hlb; simp
      · by_cases hla : l = a
        · subst hla; simp [hlb]
        · by_cases hlk : l = k
          · subst hlk; simp [hlb, hla, hLk]
          · simp only [Function.update_apply, hlb, hla, hlk, if_false]
            rw [hLinv.2.2.2.2 l hlk hla hlb, e3l l hlk hla hlb]
    have := hD.1
    dsimp only
    rw [← hF]
    exact this
  · refine hD.2.trans ?_
    set W := wd v
    set W' := Nat.size (3 * M)
    have hW' : W' ≤ 2 * W + 5 := by
      have hi : v i < 2 ^ W := wd_lt v i
      have hj : v j < 2 ^ W := wd_lt v j
      have hs : Finset.univ.sup v < 2 ^ W := by
        rw [Finset.sup_lt_iff (by rw [bot_eq_zero]; positivity)]; exact fun l _ => wd_lt v l
      have h4 : 2 ^ W * 2 ^ W = 4 ^ W := by rw [← mul_pow]; norm_num
      have hij : v i * v j < 4 ^ W := by rw [← h4]; exact Nat.mul_lt_mul'' hi hj
      have h2W : 2 ^ W ≤ 4 ^ W := Nat.pow_le_pow_left (by norm_num) W
      have : 3 * M < 2 ^ (2 * W + 5) := by
        have e : 2 ^ (2 * W + 5) = 32 * 4 ^ W := by rw [pow_add, pow_mul]; ring
        have e2 : 3 * M = 6 * (v i * v j) + 3 * v i + 3 * v j + 3 * Finset.univ.sup v := by rw [hMdef]; ring
        rw [e, e2]; omega
      exact size_lt_pow this
    have hWW : W ≤ W' := by
      refine (wd_le_size_of_le v M fun l => ?_).trans (size_le_of_le (by omega))
      have := Finset.le_sup (f := v) (Finset.mem_univ l); omega
    have hsk : skW W' ≤ skW (2 * W + 5) := skW_mono hW'
    -- small steps
    have hsmall : ∀ w : Regs r, wd w ≤ W' → (stepK w : ℝ≥0∞) ≤ skW W' := fun w hw => by
      exact_mod_cast stepK_le hw
    have hw1 : wd (Function.update v a (v i)) ≤ W' :=
      (wd_update_le _ _ _).trans (max_le hWW ((size_le_wd v i).trans hWW))
    have hw2 : wd (Function.update (Function.update v a (v i)) b (Function.update v a (v i) j)) ≤ W' :=
      (wd_update_le _ _ _).trans (max_le hw1 (by rw [Function.update_of_ne haj.symm]; exact (size_le_wd v j).trans hWW))
    have hwL : wd L ≤ W' := (wd_le_size_of_le L M (hbound L hLinv)).trans (size_le_of_le (by omega))
    have hwL' : wd (Function.update L a 0) ≤ W' := (wd_update_le _ _ _).trans (max_le hwL (by simp))
    -- the loop
    have hlc := loopCost_le (fun v => !decide (v b = 0)) (mulStep k a b) (fun v => Nat.size (v b))
      (mulRank hka hkb hab) (fun v => (testK v : ℝ≥0∞))
      (fun v => if (∀ l, v l ≤ M) then (4 * skW W' : ℝ≥0∞) else ⊤) (MulInv k a b v₃)
      (fun w hw ht => mulInv_step hka hkb hab v₃ w hw (by simpa using ht)) (4 * skW W')
      (fun w hw => by
        have hb := hbound w hw
        refine ⟨?_, by rw [if_pos hb]⟩
        have : wd w ≤ W' := (wd_le_size_of_le w M hb).trans (size_le_of_le (by omega))
        have h1 : (testK w : ℝ≥0∞) ≤ skW W' := by exact_mod_cast testK_le this
        calc (testK w : ℝ≥0∞) ≤ skW W' := h1
          _ ≤ 4 * skW W' := by
            have : (skW W' : ℝ≥0∞) = 1 * skW W' := (one_mul _).symm
            conv_lhs => rw [this]
            gcongr; norm_num) v₃ hinv0
    have hrank : (Nat.size (v₃ b) : ℝ≥0∞) + 1 ≤ W + 1 := by
      rw [e3b]; gcongr; exact_mod_cast size_le_wd v j
    calc (stepK v : ℝ≥0∞) + ((stepK (Function.update v a (v i)) : ℝ≥0∞) +
          ((stepK (Function.update (Function.update v a (v i)) b (Function.update v a (v i) j)) : ℝ≥0∞) +
          (loopCost (fun v => !decide (v b = 0)) (mulStep k a b) (fun v => Nat.size (v b)) (mulRank hka hkb hab)
            (fun v => (testK v : ℝ≥0∞)) (fun v => if (∀ l, v l ≤ M) then (4 * skW W' : ℝ≥0∞) else ⊤) v₃ +
          ((stepK L : ℝ≥0∞) + stepK (Function.update L a 0)))))
        ≤ skW W' + (skW W' + (skW W' + ((W + 1) * (2 * (4 * skW W')) + (skW W' + skW W')))) :=
          add_le_add (hsmall v hWW) (add_le_add (hsmall _ hw1) (add_le_add (hsmall _ hw2)
            (add_le_add (hlc.trans (by gcongr)) (add_le_add (hsmall _ hwL) (hsmall _ hwL')))))
      _ = (8 * W + 13) * skW W' := by ring
      _ ≤ mulK W := by
          rw [mulK]; push_cast; gcongr

end Mul

end

end RM

end RegularSampling
