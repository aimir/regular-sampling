/-
  M5, random LOOP components: the SAR-BF step.

  Given machine implementations of a proposal `q` (writing the encoded index `encI i` into a register `ri`) and of the
  coins `coinFor i` (reading `ri`, writing the coin into `o`), `bcRS` flips the base coin `q >>= coinFor` and restores
  its region (`bcRS_impl`). The SAR-BF step runs Huber's factory over it and then the acceptance loop.
-/
import RegularSampling.Machine.RM.RSHuber
import RegularSampling.Machine.RM.RSApprox
import RegularSampling.Sampler.Step
import RegularSampling.Sampler.Switching

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Generic implementation helpers -/

section Kit
variable {α β γ : Type} {e : ℕ}

/-- A trailing `pure` on the implemented side folds into the encoding. -/
theorem Impl.of_bind_pure {p : Rand α} {q : Rand β} {g : β → γ} {F : γ → α} {K : ℝ≥0∞}
    (h : Impl p (Rand.bind q fun b => Rand.pure (g b)) F K e) : Impl p q (F ∘ g) K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G, tsum_bind]
    simp_rw [tsum_rpure]
    rfl
  · have := h.2
    rw [cost_bind] at this
    simpa [cost_pure] using this

/-- Reassociation of the implementing side. -/
theorem Impl.reassoc {δ : Type} {p : Rand α} {f : α → Rand β} {g : β → Rand γ} {r : Rand δ} {F : δ → γ}
    {K : ℝ≥0∞} (h : Impl (Rand.bind p fun x => Rand.bind (f x) g) r F K e) :
    Impl (Rand.bind (Rand.bind p f) g) r F K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [← h.1 G, tsum_bind, tsum_bind, tsum_bind]
    simp_rw [tsum_bind]
  · rw [cost_bind_bind]; exact h.2

/-- Reassociation of the implemented side. -/
theorem Impl.reassoc_r {δ : Type} {p : Rand δ} {q : Rand α} {f : α → Rand β} {g : β → Rand γ} {F : γ → δ}
    {K : ℝ≥0∞} (h : Impl p (Rand.bind q fun x => Rand.bind (f x) g) F K e) :
    Impl p (Rand.bind (Rand.bind q f) g) F K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G, tsum_bind, tsum_bind, tsum_bind]
    simp_rw [tsum_bind]
  · rw [cost_bind_bind]; exact h.2

/-- A deterministic program implements a program with a point law, at its own cost. -/
theorem Impl.det_point {p : Rand α} {r : Rand β} {F : β → α} {a₀ : α} {b₀ : β} {K : ℝ≥0∞}
    (hp : ∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = G a₀) (hr : ∀ G : β → ℝ≥0∞, ∑' b, r.dist b * G b = G b₀)
    (hF : F b₀ = a₀) (hc : p.cost 0 ≤ K) : Impl p r F K e := by
  refine ⟨fun G => by rw [hp G, hr (fun b => G (F b)), hF], hc.trans ?_⟩
  calc K = K * 1 := (mul_one K).symm
    _ ≤ K * (r.cost e + 1) := by gcongr; exact le_add_self

/-- A trailing `pure` on the implemented side, from the encoding. -/
theorem Impl.to_bind_pure {p : Rand α} {q : Rand β} {g : β → γ} {F : γ → α} {K : ℝ≥0∞}
    (h : Impl p q (F ∘ g) K e) : Impl p (Rand.bind q fun b => Rand.pure (g b)) F K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G, tsum_bind]
    simp_rw [tsum_rpure]
    rfl
  · rw [cost_bind]; simpa [cost_pure] using h.2

/-- Leading declared work on the implementing side. -/
theorem Impl.work_left {p : Rand α} {r : Rand β} {F : β → α} {K K' : ℝ≥0∞} (W : ℕ) (h : Impl p r F K e)
    (hW : (W : ℝ≥0∞) ≤ K') : Impl (Rand.bind (Rand.work W 0) fun _ => p) r F (K + K') e := by
  refine ⟨fun G => by rw [tsum_work]; exact h.1 G, ?_⟩
  rw [Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  calc (W : ℝ≥0∞) + p.cost 0 ≤ K' * 1 + K * (r.cost e + 1) := by rw [mul_one]; exact add_le_add hW h.2
    _ ≤ K' * (r.cost e + 1) + K * (r.cost e + 1) := by gcongr; exact le_add_self
    _ = (K + K') * (r.cost e + 1) := by ring

end Kit

/-! ### The base coin -/

section Base
variable {ab : ℕ} (k : ℕ) {ι : Type}

/-- Clear a register. -/
def clrL (ri : Fin ab) : LS ab := .assign ri (.const 0)

/-- The base coin: draw `i` (into `ri`), flip `coinFor i` (into `o`), clear `ri`. -/
def bcRS (qRS cRS : RS ab) (ri : Fin ab) : RS ab := .seq qRS (.seq cRS (.det (clrL ri)))

theorem size_le_of_regs (τ : Fin ab → ℕ) (M : ℕ) (h : ∀ j, Nat.size (τ j) ≤ M) : msz τ ≤ M := msz_le_of _ _ h

/-- The cost of clearing a register. -/
theorem clr_cost_le (b : ℕ) (ri : Fin ab) (τ : Fin ab → ℕ) (M : ℕ) (hM : ∀ j, Nat.size (τ j) ≤ M) :
    ((clrL ri).steps τ * opc k (bitsS b (clrL ri) τ) : ℝ≥0∞) ≤ ((3 * opc k (max b (M + 1)) : ℕ) : ℝ≥0∞) := by
  have h1 := bitsS_le_of_straight (b₀ := b) (clrL ri) (by simp [clrL, LS.Straight]) τ hM
  have h2 : (clrL ri).bm M = 0 := by simp [clrL, LS.bm, LE.bm]
  have h3 : (clrL ri).steps τ = 3 := by simp [clrL, LS.steps, LE.steps]
  rw [h3]
  have := opc_mono' (k := k) (show bitsS b (clrL ri) τ ≤ max b (M + 1) by omega)
  exact_mod_cast Nat.mul_le_mul_left 3 this

/-- **The base coin** implements `q >>= coinFor`, restoring its region (but `o`). -/
theorem bcRS_impl (b : ℕ) (qRS cRS : RS ab) (ri o : Fin ab) (hne : ri ≠ o) (σin : Fin ab → ℕ) (hri : σin ri = 0)
    (q : Rand ι) (coinFor : ι → Rand Bool) (encI : ι → ℕ) (LI : ℕ) (hLI : ∀ i, Nat.size (encI i) ≤ LI)
    {Kq Kc : ℝ≥0∞} {e : ℕ}
    (hq : Impl (qRS.den k b σin) q (fun i => Function.update σin ri (encI i)) Kq e)
    (hc : ∀ i, q.dist i ≠ 0 → Impl (cRS.den k b (Function.update σin ri (encI i))) (coinFor i)
      (fun B => Function.update (Function.update σin ri (encI i)) o B.toNat) Kc e) :
    Impl ((bcRS qRS cRS ri).den k b σin) (Rand.bind q coinFor) (fun B => Function.update σin o B.toNat)
      (Kq + (Kc + ((3 * opc k (max b (max (msz σin) LI + 2)) : ℕ) : ℝ≥0∞))) e := by
  set K' : ℝ≥0∞ := ((3 * opc k (max b (max (msz σin) LI + 2)) : ℕ) : ℝ≥0∞) with hK'
  have hin : ∀ i, q.dist i ≠ 0 → Impl ((RS.seq cRS (.det (clrL ri))).den k b (Function.update σin ri (encI i)))
      (coinFor i) (fun B => Function.update σin o B.toNat) (Kc + K') e := by
    intro i hi
    have hdet : ∀ B : Bool, (coinFor i).dist B ≠ 0 → Impl ((RS.det (clrL ri)).den k b
        (Function.update (Function.update σin ri (encI i)) o B.toNat)) (Rand.pure B)
        (fun B => Function.update σin o B.toNat) K' e := by
      intro B _
      refine RS.impl_det_pure k b (clrL ri) _ ?_ ?_
      · funext j
        simp only [clrL, LS.exec, LE.eval, Function.update_apply]
        split_ifs <;> simp_all
      · refine (clr_cost_le k b ri _ (max (msz σin) LI + 1) fun j => ?_).trans (le_of_eq (by rw [hK']))
        simp only [Function.update_apply]
        split_ifs
        · cases B <;> simp
        · exact (hLI i).trans (by omega)
        · exact (size_le_msz σin j).trans (by omega)
    have h2 := Impl.bind (k₁ := (RS.det (clrL ri)).den k b) (k₂ := fun B => Rand.pure B) (hc i hi) hdet
    rw [RS.den]
    exact Impl.of_bind_pure (g := fun B => B) h2
  rw [bcRS, RS.den]
  exact Impl.bind (k₁ := (RS.seq cRS (.det (clrL ri))).den k b) (k₂ := coinFor) hq hin

/-- **The base coin as a family** over the ambient bit bound, as Huber's factory needs it. -/
theorem bcRS_family (qRS cRS : RS ab) (ri o : Fin ab) (hne : ri ≠ o) (σin : Fin ab → ℕ) (hri : σin ri = 0)
    (q : Rand ι) (coinFor : ι → Rand Bool) (encI : ι → ℕ) (LI : ℕ) (hLI : ∀ i, Nat.size (encI i) ≤ LI)
    (Kq Kc : ℝ≥0∞) (cq cc e₁ : ℕ)
    (hq : ∀ b, Impl (qRS.den k b σin) q (fun i => Function.update σin ri (encI i)) (Kq * (((b + 1) ^ cq : ℕ) : ℝ≥0∞)) e₁)
    (hc : ∀ b i, q.dist i ≠ 0 → Impl (cRS.den k b (Function.update σin ri (encI i))) (coinFor i)
      (fun B => Function.update (Function.update σin ri (encI i)) o B.toNat) (Kc * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e₁)
    (b : ℕ) :
    Impl ((bcRS qRS cRS ri).den k b σin) (Rand.bind q coinFor) (fun B => Function.update σin o B.toNat)
      ((Kq + Kc + ((3 * KR k (max (msz σin) LI + 2) : ℕ) : ℝ≥0∞)) *
        (((b + 1) ^ (max (max cq cc) 53) : ℕ) : ℝ≥0∞)) e₁ := by
  refine (bcRS_impl k b qRS cRS ri o hne σin hri q coinFor encI LI hLI (hq b) (fun i hi => hc b i hi)).mono ?_
  set c' := max (max cq cc) 53
  have p1 : (((b + 1) ^ cq : ℕ) : ℝ≥0∞) ≤ (((b + 1) ^ c' : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : (((b + 1) ^ cc : ℕ) : ℝ≥0∞) ≤ (((b + 1) ^ c' : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have p3 : ((3 * opc k (max b (max (msz σin) LI + 2)) : ℕ) : ℝ≥0∞) ≤
      ((3 * KR k (max (msz σin) LI + 2) : ℕ) : ℝ≥0∞) * (((b + 1) ^ c' : ℕ) : ℝ≥0∞) := by
    have h1 := opc_le_KR k (max (msz σin) LI + 2) b
    rw [max_comm] at h1
    have h2 : (b + 1) ^ 53 ≤ (b + 1) ^ c' := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Nat.cast_mul]
    exact_mod_cast (Nat.mul_le_mul_left 3 (h1.trans (Nat.mul_le_mul_left _ h2))).trans (le_of_eq (by ring))
  calc Kq * (((b + 1) ^ cq : ℕ) : ℝ≥0∞) + (Kc * (((b + 1) ^ cc : ℕ) : ℝ≥0∞) +
        ((3 * opc k (max b (max (msz σin) LI + 2)) : ℕ) : ℝ≥0∞))
      ≤ Kq * (((b + 1) ^ c' : ℕ) : ℝ≥0∞) + (Kc * (((b + 1) ^ c' : ℕ) : ℝ≥0∞) +
        ((3 * KR k (max (msz σin) LI + 2) : ℕ) : ℝ≥0∞) * (((b + 1) ^ c' : ℕ) : ℝ≥0∞)) := by gcongr
    _ = _ := by ring

end Base

/-! ### The acceptance loop -/

section Accept
variable {ab : ℕ} (k : ℕ) {ι : Type}

/-- `x := c`. -/
def setL (i : Fin ab) (c : ℕ) : LS ab := .assign i (.const c)

/-- Heads: keep `i`; clear the flag and the coin. -/
def accYes (o rf : Fin ab) : LS ab := .seq (setL rf 0) (setL o 0)

/-- Tails: clear `i` and the coin. -/
def accNo (ri o : Fin ab) : LS ab := .seq (setL ri 0) (setL o 0)

/-- One round: draw `i`, flip `coinFor i`, keep `i` on heads. -/
def accRound (qRS cRS : RS ab) (ri o rf : Fin ab) : RS ab :=
  .seq qRS (.seq cRS (.ite (.var o) (.det (accYes o rf)) (.det (accNo ri o))))

/-- **The acceptance stage**: rounds until heads. -/
def accRS (qRS cRS : RS ab) (ri o rf : Fin ab) : RS ab :=
  .seq (.det (setL rf 1)) (.loop (.var rf) (accRound qRS cRS ri o rf))

/-- The round of the acceptance stage, as a `Rand` program. -/
def accBody (q : Rand ι) (coinFor : ι → Rand Bool) : Rand (Option ι) :=
  .bind q fun i => .bind (coinFor i) fun c => .pure (if c then some i else none)

theorem accYes_straight (o rf : Fin ab) : (accYes o rf).Straight := by simp [accYes, setL, LS.Straight]
theorem accNo_straight (ri o : Fin ab) : (accNo ri o).Straight := by simp [accNo, setL, LS.Straight]

/-- The cost of a two-assignment block of constants. -/
theorem det2_cost_le (b₀ : ℕ) (s : LS ab) (hs : s.Straight) (hst : ∀ τ, s.steps τ = 6) (hbm : ∀ M, s.bm M ≤ 1)
    (τ : Fin ab → ℕ) (M : ℕ) (hM : ∀ j, Nat.size (τ j) ≤ M) :
    ((RS.det s).den k b₀ τ).cost 0 ≤ ((6 * opc k (max b₀ (M + 1)) : ℕ) : ℝ≥0∞) := by
  rw [RS.cost_det, hst]
  have h1 := bitsS_le_of_straight (b₀ := b₀) s hs τ hM
  have := opc_mono' (k := k) (show bitsS b₀ s τ ≤ max b₀ (M + 1) by have := hbm M; omega)
  exact_mod_cast Nat.mul_le_mul_left 6 this

theorem var_test_le (b₀ : ℕ) (v : Fin ab) (τ : Fin ab → ℕ) (M : ℕ) (hM : ∀ j, Nat.size (τ j) ≤ M) :
    condC k b₀ (.var v) τ + 2 * opc k (bitsE b₀ (.var v) τ) ≤ 5 * opc k (max b₀ (M + 1)) := by
  have hm := msz_le_of _ _ hM
  have h : bitsE b₀ (.var v : LE ab) τ ≤ max b₀ (M + 1) := by simp only [bitsE, LE.mb]; omega
  unfold condC
  simp only [LE.steps]
  have := opc_mono' (k := k) h
  omega

/-- The acceptance stage's constant. -/
def KAcc (Kq Kc : ℝ≥0∞) (k B : ℕ) : ℝ≥0∞ :=
  2 * (Kq + (Kc + ((20 * opc k B : ℕ) : ℝ≥0∞)) + ((5 * opc k B : ℕ) : ℝ≥0∞) + ((5 * opc k B : ℕ) : ℝ≥0∞)) +
    ((20 * opc k B : ℕ) : ℝ≥0∞)

/-- **The acceptance stage** implements `Rand.loop (accBody q coinFor)`, leaving the index in `ri`. -/
theorem accRS_impl (b₀ : ℕ) (qRS cRS : RS ab) (ri o rf : Fin ab) (h1 : ri ≠ o) (h2 : ri ≠ rf) (h3 : o ≠ rf)
    (σin : Fin ab → ℕ) (hri : σin ri = 0) (ho : σin o = 0) (hrf : σin rf = 0)
    (q : Rand ι) (coinFor : ι → Rand Bool) (encI : ι → ℕ) (decI : ℕ → ι) (hdec : ∀ i, decI (encI i) = i)
    (LI : ℕ) (hLI : ∀ i, Nat.size (encI i) ≤ LI) {Kq Kc : ℝ≥0∞} {e : ℕ} (hq1 : 1 ≤ q.cost e)
    (hq : Impl (qRS.den k b₀ (Function.update σin rf 1)) q
      (fun i => Function.update (Function.update σin rf 1) ri (encI i)) Kq e)
    (hc : ∀ i, q.dist i ≠ 0 → Impl (cRS.den k b₀ (Function.update (Function.update σin rf 1) ri (encI i)))
      (coinFor i) (fun B => Function.update (Function.update (Function.update σin rf 1) ri (encI i)) o B.toNat)
      Kc e) :
    Impl ((accRS qRS cRS ri o rf).den k b₀ σin) (Rand.loop (accBody q coinFor))
      (fun i => Function.update σin ri (encI i)) (KAcc Kq Kc k (max b₀ (max (msz σin) LI + 2))) e := by
  classical
  set M := max (msz σin) LI + 1 with hM
  set B := max b₀ (M + 1) with hB
  set σ₁ := Function.update σin rf 1 with hσ₁
  let E : Unit → Fin ab → ℕ := fun _ => σ₁
  let Eout : ι → Fin ab → ℕ := fun i => Function.update σin ri (encI i)
  have sM : ∀ (τ : Fin ab → ℕ), (∀ j, τ j = σin j ∨ τ j ≤ 1 ∨ ∃ i, τ j = encI i) → ∀ j, Nat.size (τ j) ≤ M := by
    intro τ hτ j
    rcases hτ j with h | h | ⟨i, h⟩
    · rw [h]; exact (size_le_msz σin j).trans (by omega)
    · exact (Nat.size_le_size h).trans (by rw [Nat.size_one]; omega)
    · rw [h]; exact (hLI i).trans (by omega)
  have upd_cases : ∀ (τ : Fin ab → ℕ) (x : ℕ) (r : Fin ab), (∀ j, τ j = σin j ∨ τ j ≤ 1 ∨ ∃ i, τ j = encI i) →
      (x ≤ 1 ∨ ∃ i, x = encI i) → ∀ j, Function.update τ r x j = σin j ∨ Function.update τ r x j ≤ 1 ∨
        ∃ i, Function.update τ r x j = encI i := by
    intro τ x r hτ hx j
    by_cases hj : j = r
    · subst hj; rw [Function.update_self]; rcases hx with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rw [Function.update_of_ne hj]; exact hτ j
  have base_cases : ∀ j, σin j = σin j ∨ σin j ≤ 1 ∨ ∃ i, σin j = encI i := fun j => Or.inl rfl
  -- the round's deterministic tail, for coin `c`
  have htail : ∀ (i : ι) (c : Bool), Impl (Rand.bind ((RS.ite (.var o) (.det (accYes o rf)) (.det (accNo ri o))).den k b₀
      (Function.update (Function.update σ₁ ri (encI i)) o c.toNat)) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var rf) σ') 0) fun _ => Rand.pure σ')
      (Rand.bind (Rand.pure (if c then some i else none)) fun x =>
        Rand.pure (match x with | none => Sum.inl () | some a => Sum.inr a))
      (Sum.elim E Eout) ((20 * opc k B : ℕ) : ℝ≥0∞) e := by
    intro i c
    set τ := Function.update (Function.update σ₁ ri (encI i)) o c.toNat with hτ
    have hτs : ∀ j, Nat.size (τ j) ≤ M := sM τ (upd_cases _ _ _ (upd_cases _ _ _ (upd_cases _ _ _ base_cases
      (Or.inl le_rfl)) (Or.inr ⟨i, rfl⟩)) (Or.inl (by cases c <;> simp)))
    have hyes : (accYes o rf).exec τ = Eout i := by
      funext j; simp only [accYes, setL, LS.exec, LE.eval, Eout, hτ, hσ₁, Function.update_apply]
      split_ifs <;> simp_all
    have hno : (accNo ri o).exec τ = σ₁ := by
      funext j; simp only [accNo, setL, LS.exec, LE.eval, hτ, hσ₁, Function.update_apply]
      split_ifs <;> simp_all
    have hov : (RS.ite (.var o) (.det (accYes o rf)) (.det (accNo ri o))).den k b₀ τ =
        Rand.bind (Rand.work (condC k b₀ (.var o) τ + 2 * opc k (bitsE b₀ (.var o) τ)) 0) fun _ =>
          if (LE.var o : LE ab).eval τ ≠ 0 then (RS.det (accYes o rf)).den k b₀ τ
          else (RS.det (accNo ri o)).den k b₀ τ := rfl
    have hoc : (LE.var o : LE ab).eval τ ≠ 0 ↔ c = true := by
      simp only [LE.eval, hτ, Function.update_self]; cases c <;> simp
    refine Impl.det_point (a₀ := if c then Eout i else σ₁) (b₀ := if c then Sum.inr i else Sum.inl ())
      (fun G => ?_) (fun G => ?_) (by cases c <;> rfl) ?_
    · rw [tsum_bind, hov, tsum_work]
      by_cases hc' : c = true
      · rw [if_pos (hoc.2 hc'), RS.den, tsum_work, tsum_rpure, tsum_work, tsum_rpure, hyes, if_pos hc']
      · rw [if_neg (fun h => hc' (hoc.1 h)), RS.den, tsum_work, tsum_rpure, tsum_work, tsum_rpure, hno,
          if_neg hc']
    · rw [tsum_bind, tsum_rpure, tsum_rpure]; cases c <;> rfl
    · have hpt : ∀ G : (Fin ab → ℕ) → ℝ≥0∞, ∑' a, ((RS.ite (.var o) (.det (accYes o rf))
          (.det (accNo ri o))).den k b₀ τ).dist a * G a = G (if c then Eout i else σ₁) := fun G => by
        rw [hov, tsum_work]
        by_cases hc' : c = true
        · rw [if_pos (hoc.2 hc'), RS.den, tsum_work, tsum_rpure, hyes, if_pos hc']
        · rw [if_neg (fun h => hc' (hoc.1 h)), RS.den, tsum_work, tsum_rpure, hno, if_neg hc']
      have ha₀ : ∀ j, Nat.size ((if c then Eout i else σ₁) j) ≤ M := by
        cases c
        · exact sM _ (upd_cases _ _ _ base_cases (Or.inl le_rfl))
        · exact sM _ (upd_cases _ _ _ base_cases (Or.inr ⟨i, rfl⟩))
      have t1 := var_test_le k b₀ o τ M hτs
      have t2 := var_test_le k b₀ rf _ M ha₀
      have hyesc := det2_cost_le k b₀ (accYes o rf) (accYes_straight o rf)
        (fun _ => by simp [accYes, setL, LS.steps, LE.steps]) (fun _ => by simp [accYes, setL, LS.bm, LE.bm]) τ M hτs
      have hnoc := det2_cost_le k b₀ (accNo ri o) (accNo_straight ri o)
        (fun _ => by simp [accNo, setL, LS.steps, LE.steps]) (fun _ => by simp [accNo, setL, LS.bm, LE.bm]) τ M hτs
      rw [← hB] at t1 t2 hyesc hnoc
      rw [cost_bind, hpt (fun σ' => (Rand.bind (Rand.work (condC k b₀ (.var rf) σ') 0) fun _ =>
        Rand.pure σ').cost 0), cost_work_pure, hov, Rand.cost_bind_work]
      simp only [pow_zero, mul_one]
      have hbr : (if (LE.var o : LE ab).eval τ ≠ 0 then (RS.det (accYes o rf)).den k b₀ τ
          else (RS.det (accNo ri o)).den k b₀ τ).cost 0 ≤ ((6 * opc k B : ℕ) : ℝ≥0∞) := by
        split_ifs
        · exact hyesc
        · exact hnoc
      have e1 : ((condC k b₀ (.var o) τ + 2 * opc k (bitsE b₀ (.var o) τ) : ℕ) : ℝ≥0∞) ≤
          ((5 * opc k B : ℕ) : ℝ≥0∞) := by exact_mod_cast t1
      have e3 : (condC k b₀ (.var rf) (if c then Eout i else σ₁) : ℝ≥0∞) ≤ ((5 * opc k B : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (Nat.le_add_right _ _).trans t2
      refine (add_le_add (add_le_add e1 hbr) e3).trans ?_
      rw [← Nat.cast_add, ← Nat.cast_add]
      exact_mod_cast (by omega : 5 * opc k B + 6 * opc k B + 5 * opc k B ≤ 20 * opc k B)
  -- the round
  have hstep : ∀ s : Unit, Impl (Rand.bind ((accRound qRS cRS ri o rf).den k b₀ (E s)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ (.var rf) σ') 0) fun _ => Rand.pure σ') (loopBody (accBody q coinFor))
      (Sum.elim E Eout) (Kq + (Kc + ((20 * opc k B : ℕ) : ℝ≥0∞))) e := by
    intro _
    rw [accRound, RS.den, loopBody, accBody]
    refine Impl.reassoc (Impl.reassoc_r ?_)
    refine Impl.bind hq fun i hi => ?_
    rw [RS.den]
    refine Impl.reassoc (Impl.reassoc_r ?_)
    exact Impl.bind (hc i hi) fun c _ => htail i c
  -- the loop's overheads
  have hσ₁s : ∀ j, Nat.size (σ₁ j) ≤ M := sM _ (upd_cases _ _ _ base_cases (Or.inl le_rfl))
  have hEo : ∀ i, ∀ j, Nat.size (Eout i j) ≤ M := fun i => sM _ (upd_cases _ _ _ base_cases (Or.inr ⟨i, rfl⟩))
  have hov : ∀ s : Unit, (2 * opc k (bitsE b₀ (.var rf) (E s)) : ℝ≥0∞) ≤
      ((5 * opc k B : ℕ) : ℝ≥0∞) * ((loopBody (accBody q coinFor)).cost e + 1) := by
    intro _
    have h := var_test_le k b₀ rf σ₁ M hσ₁s
    rw [← hB] at h
    calc (2 * opc k (bitsE b₀ (.var rf) (E ())) : ℝ≥0∞) = ((2 * opc k (bitsE b₀ (.var rf) σ₁) : ℕ) : ℝ≥0∞) := by
          push_cast; rfl
      _ ≤ ((5 * opc k B : ℕ) : ℝ≥0∞) := by exact_mod_cast (Nat.le_add_left _ _).trans h
      _ = ((5 * opc k B : ℕ) : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; exact le_add_self
  have hovOut : ∀ i, (2 * opc k (bitsE b₀ (.var rf) (Eout i)) : ℝ≥0∞) ≤ ((5 * opc k B : ℕ) : ℝ≥0∞) := by
    intro i
    have h := var_test_le k b₀ rf (Eout i) M (hEo i)
    rw [← hB] at h
    calc (2 * opc k (bitsE b₀ (.var rf) (Eout i)) : ℝ≥0∞) = ((2 * opc k (bitsE b₀ (.var rf) (Eout i)) : ℕ) : ℝ≥0∞) := by
          push_cast; rfl
      _ ≤ _ := by exact_mod_cast (Nat.le_add_left _ _).trans h
  have hcost : ∀ s : Unit, 1 ≤ (loopBody (accBody q coinFor)).cost e := by
    intro _
    rw [Rand.loopBody_cost, accBody, cost_bind]
    exact hq1.trans le_self_add
  have hcE : ∀ s : Unit, (LE.var rf : LE ab).eval (E s) ≠ 0 := fun _ => by
    simp [LE.eval, E, hσ₁]
  have hcOut : ∀ i, (LE.var rf : LE ab).eval (Eout i) = 0 := fun i => by
    simp [LE.eval, Eout, Function.update_apply, Ne.symm h2, hrf]
  have hiter := RS.impl_loop (e := e) k b₀ (.var rf) (accRound qRS cRS ri o rf) (fun _ => loopBody (accBody q coinFor))
    E Eout (fun _ => ()) (fun _ => rfl) (fun τ => decI (τ ri)) (fun i => by simp [Eout, hdec]) hcE hcOut _ _ _
    hstep hov hovOut hcost ()
  -- the start, and the loop's first test
  have hσs : ∀ j, Nat.size (σin j) ≤ M := sM _ base_cases
  have hsetx : (setL rf 1).exec σin = σ₁ := by simp [setL, LS.exec, LE.eval, hσ₁]
  have hstart_cost : ((RS.det (setL rf 1)).den k b₀ σin).cost 0 ≤ ((3 * opc k B : ℕ) : ℝ≥0∞) := by
    rw [RS.cost_det]
    have h1 := bitsS_le_of_straight (b₀ := b₀) (setL rf 1) (by simp [setL, LS.Straight]) σin hσs
    have h2 : (setL rf 1).bm M ≤ 1 := by simp [setL, LS.bm, LE.bm]
    have h3 : (setL rf 1).steps σin = 3 := by simp [setL, LS.steps, LE.steps]
    rw [h3]
    have := opc_mono' (k := k) (show bitsS b₀ (setL rf 1) σin ≤ B by omega)
    exact_mod_cast Nat.mul_le_mul_left 3 this
  have hc0 : (condC k b₀ (.var rf) σ₁ : ℝ≥0∞) ≤ ((5 * opc k B : ℕ) : ℝ≥0∞) := by
    have h := var_test_le k b₀ rf σ₁ M hσ₁s
    rw [← hB] at h
    exact_mod_cast (Nat.le_add_right _ _).trans h
  refine ⟨fun G => ?_, ?_⟩
  · rw [accRS, law_seq', RS.den, tsum_work, tsum_rpure, hsetx, RS.den, tsum_work]
    exact hiter.1 G
  rw [accRS, cost_seq_eq]
  have hdet_law : ∀ G : (Fin ab → ℕ) → ℝ≥0∞, ∑' x, ((RS.det (setL rf 1)).den k b₀ σin).dist x * G x = G σ₁ :=
    fun G => by rw [RS.den, tsum_work, tsum_rpure, hsetx]
  rw [hdet_law (fun x => (RS.den k b₀ (.loop (.var rf) (accRound qRS cRS ri o rf)) x).cost 0)]
  have hloop_eq : (RS.den k b₀ (.loop (.var rf) (accRound qRS cRS ri o rf)) σ₁).cost 0 =
      (condC k b₀ (.var rf) σ₁ : ℝ≥0∞) +
        (Rand.iter σ₁ (loopBodyD k b₀ (.var rf) ((accRound qRS cRS ri o rf).den k b₀))).cost 0 := by
    rw [RS.den, Rand.cost_bind_work]; simp
  rw [hloop_eq]
  have hl := hiter.2
  unfold KAcc
  rw [show Rand.loop (accBody q coinFor) = Rand.iter () (fun _ => Rand.loopBody (accBody q coinFor)) from rfl]
  generalize (Rand.iter () (fun _ => Rand.loopBody (accBody q coinFor))).cost e = T at hl ⊢
  generalize Kq + (Kc + ((20 * opc k B : ℕ) : ℝ≥0∞)) + ((5 * opc k B : ℕ) : ℝ≥0∞) +
    ((5 * opc k B : ℕ) : ℝ≥0∞) = L at hl ⊢
  calc ((RS.det (setL rf 1)).den k b₀ σin).cost 0 + ((condC k b₀ (.var rf) σ₁ : ℝ≥0∞) +
        (Rand.iter σ₁ (loopBodyD k b₀ (.var rf) ((accRound qRS cRS ri o rf).den k b₀))).cost 0)
      ≤ ((3 * opc k B : ℕ) : ℝ≥0∞) + (((5 * opc k B : ℕ) : ℝ≥0∞) + 2 * L * (T + 1)) := by gcongr
    _ ≤ ((20 * opc k B : ℕ) : ℝ≥0∞) * (T + 1) + 2 * L * (T + 1) := by
        rw [← add_assoc, ← Nat.cast_add]
        gcongr
        calc ((3 * opc k B + 5 * opc k B : ℕ) : ℝ≥0∞) ≤ ((20 * opc k B : ℕ) : ℝ≥0∞) := by
              exact_mod_cast (by omega)
          _ = ((20 * opc k B : ℕ) : ℝ≥0∞) * 1 := (mul_one _).symm
          _ ≤ _ := by gcongr; exact le_add_self
    _ = (2 * L + ((20 * opc k B : ℕ) : ℝ≥0∞)) * (T + 1) := by ring

end Accept

/-! ### The step -/

section Step
variable {ab : ℕ} (k : ℕ) {ι : Type}

/-- Huber's result. -/
def tH (ab : ℕ) : LE (22 + PR + ab) := .var (Fin.castAdd ab (vP 3))

/-- **The SAR-BF step**: Huber's factory over the base coin; on heads, the acceptance stage in the base region. -/
def sarbfRS (qRS cRS : RS ab) (ri o rf : Fin ab) : RS (22 + PR + ab) :=
  .seq (huberRS (bcRS qRS cRS ri) o)
    (.ite (tH ab) ((accRS qRS cRS ri o rf).rename (Fin.natAdd (22 + PR))) (.det .skip))

/-- The Huber registers at exit with flag `f`. -/
def hzero (f : ℕ) : Fin (22 + PR) → ℕ := reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 f) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)

/-- The step's result: the flag, and the index in `ri`. -/
def sbOut (σin : Fin ab → ℕ) (ri : Fin ab) (encI : ι → ℕ) : Option ι → Fin (22 + PR + ab) → ℕ
  | none => Fin.append (hzero 0) σin
  | some i => Fin.append (hzero 1) (Function.update σin ri (encI i))

theorem phOut_eq (σin : Fin ab → ℕ) (b : Bool) : phOut σin b = Fin.append (hzero b.toNat) σin := rfl

theorem msz_hzero_le (f : ℕ) (hf : f ≤ 1) : msz (hzero f) ≤ 1 := by
  have h0 : Nat.size 0 ≤ 1 := by simp
  have h1 : Nat.size f ≤ 1 := (Nat.size_le_size hf).trans (by simp)
  refine msz_le_of _ _ (size_reg_le _ _ _ _ _ 1 (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ 1 h0 h0 h0 h0 h0 h0 h0 h0 h0 h0
    h0 h0 h0) (size_p4_le _ _ _ _ 1 h0 h0 h0 h1) (size_q11_le _ _ _ _ 1 h0 h0 h0 h0) (size_g3_le _ _ 1 h0 h0)
    (size_p4_le _ _ _ _ 1 h0 h0 h0 h0))

theorem den_ite_eq {a : ℕ} (b₀ : ℕ) (c : LE a) (p q : RS a) (σ : Fin a → ℕ) :
    (RS.ite c p q).den k b₀ σ = Rand.bind (Rand.work (condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ)) 0) fun _ =>
      if c.eval σ ≠ 0 then p.den k b₀ σ else q.den k b₀ σ := rfl

theorem KAcc_mono {Kq Kq' Kc Kc' : ℝ≥0∞} {B B' : ℕ} (h1 : Kq ≤ Kq') (h2 : Kc ≤ Kc') (h3 : B ≤ B') :
    KAcc Kq Kc k B ≤ KAcc Kq' Kc' k B' := by
  unfold KAcc
  have := opc_mono' (k := k) h3
  gcongr

/-- The constant of the SAR-BF step. -/
def KSb (Kq Kc KqA KcA : ℝ≥0∞) (cq cc cqA ccA k b m LI : ℕ) : ℝ≥0∞ :=
  KHuber (Kq + Kc + ((3 * KR k (max m LI + 2) : ℕ) : ℝ≥0∞)) (max (max cq cc) 53) k b m +
    (KAcc (KqA * (((max b 1 + 1) ^ cqA : ℕ) : ℝ≥0∞)) (KcA * (((max b 1 + 1) ^ ccA : ℕ) : ℝ≥0∞)) k
      (max (max b 1) (max m LI + 2)) + ((10 * opc k (max b (m + 2)) : ℕ) : ℝ≥0∞))

/-- **The SAR-BF step, implemented**: Huber's factory with constant `B̃` and slack `ε` over the base coin, then the
acceptance stage, given machine implementations of the proposal and of the coins (as families over the ambient bit
bound, from the base region and from the acceptance stage's region). -/
theorem sarbfRS_impl (b₀ : ℕ) (qRS cRS : RS ab) (ri o rf : Fin ab) (h1 : ri ≠ o) (h2 : ri ≠ rf) (h3 : o ≠ rf)
    (σin : Fin ab → ℕ) (hri : σin ri = 0) (ho : σin o = 0) (hrf : σin rf = 0)
    (q : Rand ι) (coinFor : ι → Rand Bool) (hqm : q.mass = 1) (hcm : ∀ i, (coinFor i).mass = 1)
    (encI : ι → ℕ) (decI : ℕ → ι) (hdec : ∀ i, decI (encI i) = i) (LI : ℕ) (hLI : ∀ i, Nat.size (encI i) ≤ LI)
    (Kq Kc : ℝ≥0∞) (cq cc e₁ : ℕ)
    (hq : ∀ b, Impl (qRS.den k b σin) q (fun i => Function.update σin ri (encI i))
      (Kq * (((b + 1) ^ cq : ℕ) : ℝ≥0∞)) e₁)
    (hc : ∀ b i, q.dist i ≠ 0 → Impl (cRS.den k b (Function.update σin ri (encI i))) (coinFor i)
      (fun B => Function.update (Function.update σin ri (encI i)) o B.toNat) (Kc * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e₁)
    (hq1 : 1 ≤ q.cost e₁) (KqA KcA : ℝ≥0∞) (cqA ccA : ℕ) {e : ℕ}
    (hqA : ∀ b, Impl (qRS.den k b (Function.update σin rf 1)) q
      (fun i => Function.update (Function.update σin rf 1) ri (encI i)) (KqA * (((b + 1) ^ cqA : ℕ) : ℝ≥0∞)) e)
    (hcA : ∀ b i, q.dist i ≠ 0 → Impl (cRS.den k b (Function.update (Function.update σin rf 1) ri (encI i)))
      (coinFor i) (fun B => Function.update (Function.update (Function.update σin rf 1) ri (encI i)) o B.toNat)
      (KcA * (((b + 1) ^ ccA : ℕ) : ℝ≥0∞)) e)
    (hq1e : 1 ≤ q.cost e) (Bt ε : ℚ) (hBt : 2 ≤ Bt) (hε : 0 < ε) (hε1 : ε ≤ 161 / 250)
    (he : max (max cq cc) 53 + e₁ ≤ e) (he' : 160 ≤ e) :
    Impl ((sarbfRS qRS cRS ri o rf).den k b₀ (hIn σin Bt.num.toNat Bt.den ε.num.toNat ε.den))
      (sarbfStep q coinFor Bt ε) (sbOut σin ri encI) (KSb Kq Kc KqA KcA cq cc cqA ccA k b₀ (msz σin) LI) e := by
  classical
  set m := msz σin with hm
  have hbase := bcRS_family k qRS cRS ri o h1 σin hri q coinFor encI LI hLI Kq Kc cq cc e₁ hq hc
  have hmass : (Rand.bind q coinFor).mass = 1 := by
    rw [Rand.mass_bind_of q coinFor (fun i _ => hcm i)]; exact hqm
  have hb1 : 1 ≤ (Rand.bind q coinFor).cost e₁ := hq1.trans (by rw [cost_bind]; exact le_self_add)
  have hH := huber_impl k b₀ (bcRS qRS cRS ri) o σin ho (Rand.bind q coinFor) hmass _ _ e₁ hbase hb1 Bt ε hBt hε
    hε1 he he'
  rw [← hm] at hH
  unfold KSb
  rw [sarbfRS, RS.den, sarbfStep]
  refine Impl.bind hH fun h _ => ?_
  -- the continuation
  have hsz : ∀ (f : ℕ), f ≤ 1 → ∀ (σ : Fin ab → ℕ), msz σ ≤ m → ∀ j, Nat.size (Fin.append (hzero f) σ j) ≤ m + 1 := by
    intro f hf σ hσ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact (size_le_msz _ i).trans ((msz_hzero_le f hf).trans (by omega))
    · simp only [Fin.append_right]; exact (size_le_msz σ i).trans (by omega)
  have hph : ∀ j, Nat.size (phOut σin h j) ≤ m + 1 := by
    rw [phOut_eq]; exact hsz _ (by cases h <;> simp) σin le_rfl
  have hW := var_test_le k b₀ (Fin.castAdd ab (vP 3)) (phOut σin h) (m + 1) hph
  set B := max (max b₀ 1) (max m LI + 2) with hB
  rw [den_ite_eq]
  refine Impl.work_left _ ?_ (by exact_mod_cast hW.trans (Nat.mul_le_mul (by norm_num) le_rfl))
  cases h
  · -- tails
    have hne : ¬ ((tH ab).eval (phOut σin false) ≠ 0) := by
      simp [tH, LE.eval, phOut_eq, hzero, Fin.append_left]
    rw [if_neg hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Impl.det_point (a₀ := phOut σin false) (b₀ := none) (fun G => ?_) (fun G => by rw [tsum_rpure]) rfl ?_
    · rw [RS.den, tsum_work, tsum_rpure]; rfl
    · rw [RS.cost_det]
      have hb : bitsS b₀ (LS.skip : LS (22 + PR + ab)) (phOut σin false) ≤ B := by
        have := msz_le_of _ _ hph
        simp only [bitsS, LS.mb]; omega
      have h20 : (LS.skip : LS (22 + PR + ab)).steps (phOut σin false) * opc k (bitsS b₀ LS.skip (phOut σin false))
          ≤ 20 * opc k B := by
        rw [show (LS.skip : LS (22 + PR + ab)).steps (phOut σin false) = 1 from rfl, one_mul]
        exact (opc_mono' hb).trans (Nat.le_mul_of_pos_left _ (by norm_num))
      refine (Nat.cast_le.2 h20).trans ?_
      unfold KAcc; exact le_add_self
  · -- heads
    have hpos : (tH ab).eval (phOut σin true) ≠ 0 := by
      simp [tH, LE.eval, phOut_eq, hzero, Fin.append_left]
    rw [if_pos hpos]
    simp only [↓reduceIte]
    refine Impl.to_bind_pure (g := some) ?_
    have hm' : mszOut (Fin.natAdd (22 + PR)) (phOut σin true) ≤ 1 := by
      rw [phOut_eq]; exact (mszOut_natAdd_le _ _).trans (msz_hzero_le _ (by simp))
    set b' := max b₀ (mszOut (Fin.natAdd (22 + PR)) (phOut σin true)) with hb'
    have hb'1 : b' ≤ max b₀ 1 := by omega
    have hacc := accRS_impl k b' qRS cRS ri o rf h1 h2 h3 σin hri ho hrf q coinFor encI decI hdec LI hLI hq1e
      (hqA b') (hcA b')
    have hcomp : phOut σin true ∘ Fin.natAdd (22 + PR) = σin := by rw [phOut_eq]; exact append_comp_natAdd' _ _
    rw [← hcomp] at hacc
    have hren := Impl.rename (Fin.natAdd_injective _ _) k b₀ (accRS qRS cRS ri o rf) (phOut σin true) hacc
    have henc : (fun x => merge (Fin.natAdd (22 + PR)) (phOut σin true)
        (Function.update (phOut σin true ∘ Fin.natAdd (22 + PR)) ri (encI x))) = sbOut σin ri encI ∘ some := by
      funext x; rw [hcomp, phOut_eq, merge_natAdd]; rfl
    rw [henc] at hren
    refine hren.mono (KAcc_mono k ?_ ?_ ?_)
    · gcongr
    · gcongr
    · rw [hcomp]; omega

end Step

end Comp
end
end RM
end RegularSampling
