/-
  M5, layer LN: a library of N-level programs.

  * Combinators for programs over `k + 1` variables (`N.set`, `N.add`, …, `N.ite`, `N.while_`; tests read
    variable 0).
  * `Impl p q F K e`: the law of `p` is the law of `q` pushed forward by `F`, and the cost of `p` is at most `K` times
    the cost of `q` plus one. It composes along binds, and gives `Sim` through a left inverse of `F`.
  * Random bits: `bitsN` implements `Rand.bits L`.
-/
import RegularSampling.Machine.RM.NCode
import RegularSampling.Machine.RM.NSim
import RegularSampling.Prob.Basic

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Combinators -/

namespace N

variable {k : ℕ}

/-- `ν i := c`. -/
def set (i : Fin (k + 1)) (c : ℕ) : NCode (k + 1) := .op _ _ (nSetI i c)
/-- `ν i := ν j`. -/
def copy (i j : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nCopyI i j)
/-- `ν i := ν j + ν l`. -/
def add (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nAddI i j l)
/-- `ν i := ν j − ν l`. -/
def sub (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nSubI i j l)
/-- `ν i := ν j · ν l`. -/
def mul (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nMulI i j l)
/-- `ν i := ν j / ν l`. -/
def div (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nDivI i j l)
/-- `ν i := ν j % ν l`. -/
def mod (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nModI i j l)
/-- `ν i := [ν j < ν l]`. -/
def lt (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nLtI i j l)
/-- `ν i := coin`. -/
def coin (i : Fin (k + 1)) : NCode (k + 1) := .rnd _ _ (nCoinI i)
/-- `if ν 0 ≠ 0 then p else q`. -/
def ite (p q : NCode (k + 1)) : NCode (k + 1) := .ite _ _ (nTest k) p q
/-- `while ν 0 ≠ 0 do p`. -/
def while_ (p : NCode (k + 1)) : NCode (k + 1) := .loop _ _ (nTest k) p

end N

/-! ### Implementations -/

/-- `p` implements `q` through `F`: the law of `p` is the law of `q` pushed forward by `F`, at cost overhead `K`. -/
def Impl {α β : Type} (p : Rand α) (q : Rand β) (F : β → α) (K : ℝ≥0∞) (e : ℕ) : Prop :=
  (∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = ∑' b, q.dist b * G (F b)) ∧ p.cost 0 ≤ K * (q.cost e + 1)

namespace Impl

variable {α β γ δ : Type} {e : ℕ}

theorem toSim {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) (f : α → β)
    (hf : ∀ b, q.dist b ≠ 0 → f (F b) = b) : Sim p f q K e := by
  refine ⟨fun G => ?_, h.2⟩
  rw [h.1 (fun a => G (f a))]
  exact tsum_congr_supp _ _ _ fun b hb => by rw [hf b hb]

theorem mono {p : Rand α} {q : Rand β} {F : β → α} {K K' : ℝ≥0∞} (h : Impl p q F K e) (hK : K ≤ K') :
    Impl p q F K' e := ⟨h.1, h.2.trans (by gcongr)⟩

/-- **Sequencing.** -/
theorem bind {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) {k₁ : α → Rand γ}
    {k₂ : β → Rand δ} {G' : δ → γ} {K' : ℝ≥0∞} (hk : ∀ b, q.dist b ≠ 0 → Impl (k₁ (F b)) (k₂ b) G' K' e) :
    Impl (Rand.bind p k₁) (Rand.bind q k₂) G' (K + K') e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind, tsum_bind, h.1 (fun a => ∑' y, (k₁ a).dist y * G y)]
    exact tsum_congr_supp _ _ _ fun b hb => (hk b hb).1 G
  · rw [cost_bind, cost_bind, h.1 (fun a => (k₁ a).cost 0)]
    have hL : ∑' b, q.dist b * (K' * ((k₂ b).cost e + 1)) =
        K' * (∑' b, q.dist b * (k₂ b).cost e + ∑' b, q.dist b * 1) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun b => ?_
      ring
    set c₁ := q.cost e
    set c₂ := ∑' b, q.dist b * (k₂ b).cost e
    calc p.cost 0 + ∑' b, q.dist b * (k₁ (F b)).cost 0
        ≤ K * (c₁ + 1) + ∑' b, q.dist b * (K' * ((k₂ b).cost e + 1)) :=
          add_le_add h.2 (tsum_le_supp _ _ _ fun b hb => (hk b hb).2)
      _ ≤ K * (c₁ + 1) + K' * (c₂ + 1) := by
          rw [hL]; exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl (Sim.mass_le q)) _)
      _ ≤ K * (c₁ + c₂ + 1) + K' * (c₁ + c₂ + 1) := by
          refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
          · exact add_le_add le_self_add le_rfl
          · rw [add_assoc c₁]; exact le_add_self
      _ = (K + K') * (c₁ + c₂ + 1) := (add_mul _ _ _).symm

/-- A deterministic step implements any program of total mass one. -/
theorem det {p : Rand α} {b : α} (hpt : ∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = G b) {q : Rand β}
    (hq : ∑' u, q.dist u = 1) {K : ℝ≥0∞} (hc : p.cost 0 ≤ K * (q.cost e + 1)) : Impl p q (fun _ => b) K e := by
  refine ⟨fun G => ?_, hc⟩
  rw [hpt G, ENNReal.tsum_mul_right, hq, one_mul]

/-- The support of an implementation is the image of the implemented program's support. -/
theorem supp {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) {a : α} (ha : p.dist a ≠ 0) :
    ∃ b, q.dist b ≠ 0 ∧ a = F b := by
  classical
  have e1 := h.1 (fun y => if y = a then 1 else 0)
  rw [tsum_eq_single a (fun y hy => by simp [hy]), if_pos rfl, mul_one] at e1
  rw [e1] at ha
  obtain ⟨b, hb⟩ : ∃ b, q.dist b * (if F b = a then 1 else 0) ≠ 0 :=
    not_forall.mp (fun hn => ha (ENNReal.tsum_eq_zero.mpr hn))
  by_cases hFb : F b = a
  · rw [if_pos hFb, mul_one] at hb; exact ⟨b, hb, hFb.symm⟩
  · rw [if_neg hFb, mul_zero] at hb; exact absurd rfl hb

/-- A deterministic step implements a point mass, through any map. -/
theorem det_pure {p : Rand α} {x : β} {F : β → α} (hpt : ∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = G (F x))
    {K : ℝ≥0∞} (hc : p.cost 0 ≤ K * ((Rand.pure x : Rand β).cost e + 1)) : Impl p (Rand.pure x) F K e :=
  ⟨fun G => by rw [hpt G, tsum_rpure], hc⟩

theorem mass_work (c s : ℕ) : ∑' u, (Rand.work c s).dist u = 1 := by
  rw [tsum_unit, dist_work]

theorem mass_pure (x : α) : ∑' u, (Rand.pure x : Rand α).dist u = 1 := by
  have := tsum_rpure x (fun _ => 1); simpa using this

/-- From an implementation to a simulation of the program followed by a map. -/
theorem toSim_map {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) (f : α → γ) (m : β → γ)
    (hf : ∀ b, q.dist b ≠ 0 → f (F b) = m b) : Sim p f (Rand.bind q fun b => Rand.pure (m b)) K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 (fun a => G (f a)), tsum_bind]
    simp_rw [tsum_rpure]
    exact tsum_congr_supp _ _ _ fun b hb => by rw [hf b hb]
  · rw [cost_bind]
    simp only [cost_pure, mul_zero, tsum_zero, add_zero]
    exact h.2

/-- From a simulation whose support is recovered from the simulated result, an implementation. -/
theorem _root_.RegularSampling.RM.Sim.toImpl {p : Rand α} {f : α → β} {q : Rand β} {K : ℝ≥0∞} (h : Sim p f q K e)
    (F : β → α) (hF : ∀ a, p.dist a ≠ 0 → a = F (f a)) : Impl p q F K e := by
  refine ⟨fun G => ?_, h.2⟩
  rw [← h.1 (fun b => G (F b))]
  exact tsum_congr_supp _ _ _ fun a ha => by rw [← hF a ha]

end Impl

/-! ### Laws and costs of the constructors -/

section Laws

variable {r : ℕ} {σ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

theorem tsum_aden_op (f : σ → σ) (κ : σ → ℕ) (impl : OpImpl abs Inv f κ) (a : σ) (G : σ → ℝ≥0∞) :
    ∑' y, ((ACode.op f κ impl).aden a).dist y * G y = G (f a) := by
  rw [ACode.aden, tsum_work, tsum_rpure]

theorem cost_aden_op (f : σ → σ) (κ : σ → ℕ) (impl : OpImpl abs Inv f κ) (a : σ) :
    ((ACode.op f κ impl).aden a).cost 0 = κ a := by
  rw [ACode.aden, ACode.cost_bind_work0, cost_pure, add_zero]

theorem tsum_aden_rnd (f : Bool → σ → σ) (κ : σ → ℕ) (impl : RndImpl abs Inv f κ) (a : σ) (G : σ → ℝ≥0∞) :
    ∑' y, ((ACode.rnd f κ impl).aden a).dist y * G y = 2⁻¹ * G (f false a) + 2⁻¹ * G (f true a) := by
  rw [ACode.aden, tsum_work, tsum_coin, tsum_rpure, tsum_rpure]

theorem cost_aden_rnd (f : Bool → σ → σ) (κ : σ → ℕ) (impl : RndImpl abs Inv f κ) (a : σ) :
    ((ACode.rnd f κ impl).aden a).cost 0 = κ a + 1 := by
  rw [ACode.aden, ACode.cost_bind_work0, cost_bind, cost_coin, tsum_fintype, Fintype.sum_bool]
  simp [cost_pure]

theorem tsum_aden_seq (c₁ c₂ : ACode abs Inv) (a : σ) (G : σ → ℝ≥0∞) :
    ∑' y, ((ACode.seq c₁ c₂).aden a).dist y * G y = ∑' a', (c₁.aden a).dist a' * ∑' y, (c₂.aden a').dist y * G y := by
  rw [ACode.aden, tsum_bind]

theorem cost_aden_seq (c₁ c₂ : ACode abs Inv) (a : σ) :
    ((ACode.seq c₁ c₂).aden a).cost 0 = (c₁.aden a).cost 0 + ∑' a', (c₁.aden a).dist a' * (c₂.aden a').cost 0 := by
  rw [ACode.aden, cost_bind]

/-- A coin followed by a deterministic program. -/
theorem tsum_rnd_det (f : Bool → σ → σ) (κ : σ → ℕ) (impl : RndImpl abs Inv f κ) {A : ACode abs Inv} {F : σ → σ}
    {K : σ → ℝ≥0∞} (h : DetA A F K) (a : σ) (G : σ → ℝ≥0∞) :
    ∑' y, ((ACode.seq (.rnd f κ impl) A).aden a).dist y * G y = 2⁻¹ * G (F (f false a)) + 2⁻¹ * G (F (f true a)) := by
  rw [tsum_aden_seq, tsum_aden_rnd, (h _).1, (h _).1]

theorem cost_rnd_det (f : Bool → σ → σ) (κ : σ → ℕ) (impl : RndImpl abs Inv f κ) {A : ACode abs Inv} {F : σ → σ}
    {K : σ → ℝ≥0∞} (h : DetA A F K) (a : σ) (Kb : ℝ≥0∞) (hK : ∀ b, K (f b a) ≤ Kb) :
    ((ACode.seq (.rnd f κ impl) A).aden a).cost 0 ≤ κ a + 1 + Kb := by
  rw [cost_aden_seq, cost_aden_rnd, tsum_aden_rnd]
  refine add_le_add le_rfl ?_
  calc 2⁻¹ * (A.aden (f false a)).cost 0 + 2⁻¹ * (A.aden (f true a)).cost 0 ≤ 2⁻¹ * Kb + 2⁻¹ * Kb :=
        add_le_add (mul_le_mul_right ((h _).2.trans (hK false)) _) (mul_le_mul_right ((h _).2.trans (hK true)) _)
    _ = Kb := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end Laws

/-! ### Sizes of valuations -/

/-- The largest bit length of a variable. -/
def msz {k : ℕ} (ν : Val k) : ℕ := Finset.univ.sup fun i => Nat.size (ν i)

theorem size_le_msz {k : ℕ} (ν : Val k) (i : Fin k) : Nat.size (ν i) ≤ msz ν :=
  Finset.le_sup (f := fun i => Nat.size (ν i)) (Finset.mem_univ i)

theorem msz_update_le {k : ℕ} (ν : Val k) (i : Fin k) (x : ℕ) :
    msz (Function.update ν i x) ≤ max (msz ν) (Nat.size x) := by
  refine Finset.sup_le fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp only [Function.update_of_ne h]; exact le_max_of_le_left (size_le_msz ν j)

theorem msz_le_of {k : ℕ} (ν : Val k) (M : ℕ) (h : ∀ i, Nat.size (ν i) ≤ M) : msz ν ≤ M :=
  Finset.sup_le fun i _ => h i

theorem nsz_eq_sum {k : ℕ} (ν : Val k) : nsz ν = ∑ i, (Nat.size (ν i) + 1) := by
  unfold nsz
  rw [vsize_eq_sum, encN]
  simp [List.sum_ofFn, Nat.size_eq_bits_len]

theorem nsz_le_msz {k : ℕ} (ν : Val k) : nsz ν ≤ k * (msz ν + 1) := by
  rw [nsz_eq_sum]
  calc ∑ i, (Nat.size (ν i) + 1) ≤ ∑ _i : Fin k, (msz ν + 1) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add_right (size_le_msz ν i) 1
    _ = k * (msz ν + 1) := by simp

theorem size_add_le' (x y M : ℕ) (hx : Nat.size x ≤ M) (hy : Nat.size y ≤ M) : Nat.size (x + y) ≤ M + 1 :=
  (size_add_le x y).trans (by omega)

/-- The cost of an operation in terms of the largest variable. -/
theorem nK_le_msz {k : ℕ} (A : ℕ) (ν : Val k) (M : ℕ) (h : msz ν ≤ M) :
    nK A (nsz ν) ≤ nK A (k * (M + 1)) :=
  nK_mono le_rfl ((nsz_le_msz ν).trans (Nat.mul_le_mul_left _ (by omega)))

theorem one_le_nK (A V : ℕ) (hA : 1 ≤ A) : 1 ≤ nK A V := by
  unfold nK
  have h1 : 1 ≤ A * (V + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 1 ≤ W (A * (V + 1)) := Nat.one_le_iff_ne_zero.mpr (by unfold W U skW; positivity)
  nlinarith

theorem le_nK (A V : ℕ) : A ≤ nK A V := by
  unfold nK
  have h2 : 1 ≤ W (A * (V + 1)) := Nat.one_le_iff_ne_zero.mpr (by unfold W U skW; positivity)
  have h3 : 1 ≤ (V + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc A = A * 1 * 1 := by ring
    _ ≤ A * (V + 1) ^ 2 * W (A * (V + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2

theorem two_le_nA (k c : ℕ) : 2 ≤ nA k c := by
  unfold nA; exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ 30 * (k + 3) + c + 2 by omega) 12)

theorem U_le_nK (A V : ℕ) (hA : 1 ≤ A) : U V ≤ nK A V := by
  unfold nK
  have h1 := U_le_W V
  have h2 := W_mono (show V ≤ A * (V + 1) by nlinarith)
  have h3 : 1 ≤ A * (V + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc U V ≤ W (A * (V + 1)) := h1.trans h2
    _ = 1 * W (A * (V + 1)) := (one_mul _).symm
    _ ≤ A * (V + 1) ^ 2 * W (A * (V + 1)) := Nat.mul_le_mul_right _ h3

theorem one_le_nA (k c : ℕ) : 1 ≤ nA k c := Nat.one_le_pow _ _ (by omega)

/-- The support of a fair mixture of two points. -/
theorem supp_two {α : Type} (p : Rand α) (x₀ x₁ : α)
    (h : ∀ G : α → ℝ≥0∞, ∑' y, p.dist y * G y = 2⁻¹ * G x₀ + 2⁻¹ * G x₁) :
    ∀ y, p.dist y ≠ 0 → y = x₀ ∨ y = x₁ :=
  supp_of_law2 p id x₀ x₁ h (fun y => y = x₀ ∨ y = x₁) (Or.inl rfl) (Or.inr rfl)

/-- **Size-preserving operations**: an operation with uniform cost whose result keeps all variables within `M` bits
is a constant-cost deterministic step on the states within `M` bits. -/
theorem nOp_msz {k : ℕ} {f : Val k → Val k} {A : ℕ} (impl : OpImpl (NAbs k) (NInv k) f (fun ν => nK A (nsz ν)))
    (M : ℕ) (hf : ∀ ν, msz ν ≤ M → msz (f ν) ≤ M) :
    DetOn (.op f _ impl) (fun ν => msz ν ≤ M) f (fun _ => (nK A (k * (M + 1)) : ℝ≥0∞)) :=
  fun ν hν => ⟨(DetA.op _ _ impl ν).1, by
    refine ((DetA.op _ _ impl ν).2).trans ?_
    dsimp only
    exact_mod_cast nK_le_msz A ν M hν⟩

/-- An operation with uniform cost, as a constant-cost deterministic step on the states within `M` bits. -/
theorem nOp_le {k : ℕ} {f : Val k → Val k} {A : ℕ} (impl : OpImpl (NAbs k) (NInv k) f (fun ν => nK A (nsz ν)))
    (M : ℕ) : DetOn (.op f _ impl) (fun ν => msz ν ≤ M) f (fun _ => (nK A (k * (M + 1)) : ℝ≥0∞)) :=
  fun ν hν => ⟨(DetA.op _ _ impl ν).1, by
    refine ((DetA.op _ _ impl ν).2).trans ?_
    dsimp only
    exact_mod_cast nK_le_msz A ν M hν⟩

theorem size_mul_le' (x y M : ℕ) (hx : Nat.size x ≤ M) (hy : Nat.size y ≤ M) : Nat.size (x * y) ≤ 2 * M + 1 := by
  have := size_bits_mul x y
  simp only [Nat.size_eq_bits_len] at *
  omega

theorem msz_update_le' {k : ℕ} {ν : Val k} {M : ℕ} (h : msz ν ≤ M) (i : Fin k) {x : ℕ} (hx : Nat.size x ≤ M) :
    msz (Function.update ν i x) ≤ M :=
  (msz_update_le ν i x).trans (max_le h hx)

theorem size_toNat_le (b : Bool) : Nat.size b.toNat ≤ 1 := by cases b <;> simp

theorem size_sub_le_msz {k : ℕ} (ν : Val k) (j l : Fin k) : Nat.size (ν j - ν l) ≤ msz ν :=
  (Nat.size_le_size (Nat.sub_le _ _)).trans (size_le_msz ν j)

/-! ### Random bits -/

section Bits

variable {k : ℕ} (a p t o : Fin (k + 1))

/-- The deterministic part of a round: `t := t·p; a := a + t; t := 0; p := 2p; ν 0 := ν 0 − ν o`. -/
def bitsDet : NCode (k + 1) :=
  .seq (N.mul t t p) (.seq (N.add a a t) (.seq (N.set t 0) (.seq (N.add p p p) (N.sub 0 0 o))))

/-- One round: a coin into `t`, weighted by `ν p` and added to `ν a`. -/
def bitsBody : NCode (k + 1) := .seq (N.coin t) (bitsDet a p t o)

/-- `ν a += U · ν p` for a uniform `U < 2^(ν 0)`; at exit `ν 0 = 0` and `ν p` is multiplied by `2^(ν 0)`. -/
def bitsLoop : NCode (k + 1) := N.while_ (bitsBody a p t o)

/-- The state after the loop with random value `u`. -/
def bitsFin (ν : Val (k + 1)) (L u : ℕ) : Val (k + 1) :=
  Function.update (Function.update (Function.update ν 0 0) a (ν a + ν p * u)) p (ν p * 2 ^ L)

/-- The state after one round with coin `b`. -/
def bitsStep (ν : Val (k + 1)) (b : Bool) : Val (k + 1) :=
  Function.update (Function.update (Function.update ν a (ν a + ν p * b.toNat)) p (ν p + ν p)) 0 (ν 0 - 1)

variable {a p t o}

theorem bitsDet_det (ha0 : a ≠ 0) (hp0 : p ≠ 0) (ht0 : t ≠ 0) (hap : a ≠ p) (hat : a ≠ t) (hpt : p ≠ t)
    (hao : a ≠ o) (hpo : p ≠ o) (hto : t ≠ o) :
    DetOn (bitsDet a p t o) (fun ν => ν t ≤ 1)
      (fun ν => Function.update (Function.update (Function.update (Function.update ν a (ν a + ν t * ν p)) t 0) p
        (ν p + ν p)) 0 (ν 0 - ν o))
      (fun ν => 5 * (nK (nA (k + 1) 0) ((k + 1) * (msz ν + 2)) : ℝ≥0∞)) := by
  have h := (DetA.op _ _ (nMulI (k := k + 1) t t p)).seq ((DetA.op _ _ (nAddI a a t)).seq
    ((DetA.op _ _ (nSetI t 0)).seq ((DetA.op _ _ (nAddI p p p)).seq (DetA.op _ _ (nSubI 0 0 o)))))
  refine DetOn.mono (DetOn.of_detA h _) (fun _ h => h) (fun ν _ => ?_) (fun ν hν => ?_)
  · funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · -- all intermediate states have largest size at most `msz ν + 1`
    have hp := size_le_msz ν p
    have ha := size_le_msz ν a
    have htp : ν t * ν p ≤ ν p := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hν with h0 | h1
      · simp [h0]
      · simp [h1]
    have hs1 : Nat.size (ν t * ν p) ≤ msz ν := (Nat.size_le_size htp).trans hp
    set ν1 := Function.update ν t (ν t * ν p)
    have m1 : msz ν1 ≤ msz ν + 1 := (msz_update_le _ _ _).trans (by omega)
    have e1a : ν1 a = ν a := by simp [ν1, hat]
    have e1t : ν1 t = ν t * ν p := by simp [ν1]
    have e1p : ν1 p = ν p := by simp [ν1, hpt]
    have hs2 : Nat.size (ν1 a + ν1 t) ≤ msz ν + 1 := by
      rw [e1a, e1t]
      have := size_add_le' (ν a) (ν t * ν p) (msz ν) ha hs1
      omega
    set ν2 := Function.update ν1 a (ν1 a + ν1 t)
    have m2 : msz ν2 ≤ msz ν + 1 := (msz_update_le _ _ _).trans (max_le m1 hs2)
    set ν3 := Function.update ν2 t 0
    have m3 : msz ν3 ≤ msz ν + 1 := (msz_update_le _ _ _).trans (max_le m2 (by simp))
    have e3p : ν3 p = ν p := by simp [ν3, ν2, ν1, hpt, hap.symm]
    have hs4 : Nat.size (ν3 p + ν3 p) ≤ msz ν + 1 := by
      rw [e3p]; have := size_add_le' (ν p) (ν p) (msz ν) hp hp; omega
    set ν4 := Function.update ν3 p (ν3 p + ν3 p)
    have m4 : msz ν4 ≤ msz ν + 1 := (msz_update_le _ _ _).trans (max_le m3 hs4)
    have b0 := nK_le_msz (nA (k + 1) 0) ν (msz ν + 1) (by omega)
    have b1 := nK_le_msz (nA (k + 1) 0) ν1 (msz ν + 1) m1
    have b2 := nK_le_msz (nA (k + 1) (Nat.size 0)) ν2 (msz ν + 1) m2
    have b3 := nK_le_msz (nA (k + 1) 0) ν3 (msz ν + 1) m3
    have b4 := nK_le_msz (nA (k + 1) 0) ν4 (msz ν + 1) m4
    simp only [Nat.size_zero] at b2
    have e : (k + 1) * (msz ν + 1 + 1) = (k + 1) * (msz ν + 2) := by ring
    rw [e] at b0 b1 b2 b3 b4
    have : nK (nA (k + 1) 0) (nsz ν) + (nK (nA (k + 1) 0) (nsz ν1) + (nK (nA (k + 1) 0) (nsz ν2) +
        (nK (nA (k + 1) 0) (nsz ν3) + nK (nA (k + 1) 0) (nsz ν4)))) ≤ 5 * nK (nA (k + 1) 0) ((k + 1) * (msz ν + 2)) := by
      omega
    exact_mod_cast this

/-- The cost bound of one round of the bits loop at budget `B`. -/
def bitsC (k B : ℕ) : ℕ := 10 * nK (nA (k + 1) 0) ((k + 1) * (B + 3))

theorem bitsC_mono (k : ℕ) : Monotone (bitsC k) := fun B B' h => by
  unfold bitsC; exact Nat.mul_le_mul_left _ (nK_mono le_rfl (Nat.mul_le_mul_left _ (by omega)))

variable (ha0 : a ≠ 0) (hp0 : p ≠ 0) (ht0 : t ≠ 0) (ho0 : o ≠ 0) (hap : a ≠ p) (hat : a ≠ t) (hpt : p ≠ t)
  (hao : a ≠ o) (hpo : p ≠ o) (hto : t ≠ o)
include ha0 hp0 ht0 ho0 hap hat hpt hao hpo hto

/-- One round, from a state with `ν o = 1`, `ν t = 0`. -/
theorem tsum_bitsBody (ν : Val (k + 1)) (G : Val (k + 1) → ℝ≥0∞) :
    ∑' y, ((bitsBody a p t o).aden ν).dist y * G y =
      2⁻¹ * G (Function.update (Function.update (Function.update (Function.update ν t 0) a (ν a + 0 * ν p)) p
        (ν p + ν p)) 0 (ν 0 - ν o)) +
      2⁻¹ * G (Function.update (Function.update (Function.update (Function.update ν t 0) a (ν a + 1 * ν p)) p
        (ν p + ν p)) 0 (ν 0 - ν o)) := by
  have hd := bitsDet_det (o := o) ha0 hp0 ht0 hap hat hpt hao hpo hto
  rw [bitsBody, N.coin, tsum_aden_seq, tsum_aden_rnd]
  have e : ∀ b : Bool, ∑' y, ((bitsDet a p t o).aden (Function.update ν t b.toNat)).dist y * G y =
      G (Function.update (Function.update (Function.update (Function.update ν t 0) a (ν a + b.toNat * ν p)) p
        (ν p + ν p)) 0 (ν 0 - ν o)) := by
    intro b
    rw [((hd _ (by simp; exact Bool.toNat_le b)).1 G)]
    congr 1
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  rw [e false, e true]
  rfl

/-- **The law of the bits loop**: `ν a += ν p · U` with `U ~ bits L`. -/
theorem bitsLoop_law : ∀ (L : ℕ) (ν : Val (k + 1)), ν 0 = L → ν o = 1 → ν t = 0 → ∀ G : Val (k + 1) → ℝ≥0∞,
    ∑' y, ((bitsLoop a p t o).aden ν).dist y * G y = ∑' u, (bits L).dist u * G (bitsFin a p ν L u) := by
  intro L
  induction L with
  | zero =>
    intro ν h0 ho ht G
    rw [bitsLoop, N.while_, tsum_aden_loop, if_neg (by simp [h0])]
    simp only [bits]
    rw [tsum_rpure]
    congr 1
    funext i
    simp only [bitsFin, Function.update_apply]
    split_ifs <;> simp_all
  | succ L ih =>
    intro ν h0 ho ht G
    rw [bitsLoop, N.while_, tsum_aden_loop, if_pos (by simp [h0])]
    rw [← N.while_, ← bitsLoop]
    rw [tsum_bitsBody ha0 hp0 ht0 ho0 hap hat hpt hao hpo hto]
    rw [ih _ (by simp [h0, ho]) (by simp [ho, hpo.symm, hao.symm, hto.symm, ho0])
      (by simp [ht, hpt.symm, hat.symm, ht0]), ih _ (by simp [h0, ho]) (by simp [ho, hpo.symm, hao.symm, hto.symm, ho0])
      (by simp [ht, hpt.symm, hat.symm, ht0])]
    rw [show bits (L + 1) = Rand.bind Rand.coin (fun b => Rand.bind (bits L)
      (fun r => Rand.pure (2 * r + if b then 1 else 0))) from rfl, tsum_coin, tsum_bind, tsum_bind]
    simp only [tsum_rpure, Bool.false_eq_true, if_false, if_true]
    congr 2 <;> refine tsum_congr fun u => ?_ <;> congr 2 <;> funext i <;>
      simp only [bitsFin, Function.update_apply] <;> split_ifs <;> simp_all <;> ring

/-- **The cost of the bits loop**: at most `(2L + 2)` rounds' worth at the initial budget `msz ν + L`. -/
theorem bitsLoop_cost : ∀ ν : Val (k + 1), ν o = 1 → ν t = 0 →
    ((bitsLoop a p t o).aden ν).cost 0 ≤ (2 * ν 0 + 2 : ℕ) * (bitsC k (msz ν + ν 0) : ℝ≥0∞) := by
  intro ν ho ht
  have hA := one_le_nA (k + 1) 0
  refine cost_loop_budget _ _ (nTest k) (bitsBody a p t o) (fun ν => ν 0) (fun ν => msz ν + ν 0)
    (fun B => (bitsC k B : ℝ≥0∞)) (fun B B' h => by dsimp only; exact_mod_cast bitsC_mono k h)
    (fun ν => ν o = 1 ∧ ν t = 0) (fun ν hν => ?_) (fun ν hν htst => ?_) (fun ν hν htst ν' hν' => ?_) ν ⟨ho, ht⟩
  · -- the test
    have h1 := U_le_nK (nA (k + 1) 0) (nsz ν) hA
    have h2 := nK_le_msz (nA (k + 1) 0) ν (msz ν + ν 0 + 2) (by omega)
    have h3 : nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 2 + 1)) ≤ bitsC k (msz ν + ν 0) := by
      unfold bitsC
      have : (k + 1) * (msz ν + ν 0 + 2 + 1) = (k + 1) * (msz ν + ν 0 + 3) := by ring
      rw [this]; omega
    exact_mod_cast h1.trans (h2.trans h3)
  · -- the body
    have hd := bitsDet_det (o := o) ha0 hp0 ht0 hap hat hpt hao hpo hto
    rw [bitsBody, N.coin, cost_aden_seq, cost_aden_rnd, tsum_aden_rnd]
    have hB : msz ν + ν 0 = msz ν + ν 0 := rfl
    have hb : ∀ b : Bool, ((bitsDet a p t o).aden (Function.update ν t b.toNat)).cost 0 ≤
        5 * (nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) : ℝ≥0∞) := by
      intro b
      refine ((hd _ (by simp; exact Bool.toNat_le b)).2).trans ?_
      dsimp only
      have hm : msz (Function.update ν t b.toNat) ≤ msz ν + 1 :=
        (msz_update_le _ _ _).trans (max_le (by omega) ((Nat.size_le_size (Bool.toNat_le b)).trans (by simp)))
      have := nK_mono (A := nA (k + 1) 0) le_rfl
        (show (k + 1) * (msz (Function.update ν t b.toNat) + 2) ≤ (k + 1) * (msz ν + ν 0 + 3) from
          Nat.mul_le_mul_left _ (by omega))
      exact_mod_cast Nat.mul_le_mul_left 5 this
    have hcoin : 2 * U (nsz ν + 1) + 2 + nK (nA (k + 1) 0) (nsz ν + 2) ≤
        4 * nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) := by
      have hn : nsz ν + 2 ≤ (k + 1) * (msz ν + ν 0 + 3) := by
        have h1 := nsz_le_msz ν
        have h2 : (k + 1) * (msz ν + ν 0 + 3) = (k + 1) * (msz ν + 1) + (k + 1) * (ν 0 + 2) := by ring
        have h3 : 2 ≤ (k + 1) * (ν 0 + 2) := by nlinarith
        omega
      have e1 := (U_le_nK (nA (k + 1) 0) (nsz ν + 1) hA).trans
        (nK_mono le_rfl (show nsz ν + 1 ≤ (k + 1) * (msz ν + ν 0 + 3) by omega))
      have e2 := nK_mono (A := nA (k + 1) 0) le_rfl hn
      have e3 := (two_le_nA (k + 1) 0).trans (le_nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)))
      omega
    calc ((2 * U (nsz ν + 1) + 2 + nK (nA (k + 1) 0) (nsz ν + 2) : ℕ) : ℝ≥0∞) + 1 +
          (2⁻¹ * ((bitsDet a p t o).aden (Function.update ν t (false : Bool).toNat)).cost 0 +
            2⁻¹ * ((bitsDet a p t o).aden (Function.update ν t (true : Bool).toNat)).cost 0)
        ≤ ((4 * nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) : ℕ) : ℝ≥0∞) + 1 +
          (2⁻¹ * (5 * (nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) : ℝ≥0∞)) +
            2⁻¹ * (5 * (nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) : ℝ≥0∞))) :=
          add_le_add (add_le_add (by exact_mod_cast hcoin) le_rfl)
            (add_le_add (mul_le_mul_right (hb false) _) (mul_le_mul_right (hb true) _))
      _ ≤ (bitsC k (msz ν + ν 0) : ℝ≥0∞) := by
          rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
          have e3 := one_le_nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) hA
          unfold bitsC
          have : 4 * nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) + 1 +
              5 * nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) ≤
              10 * nK (nA (k + 1) 0) ((k + 1) * (msz ν + ν 0 + 3)) := by omega
          exact_mod_cast this
  · -- the support
    obtain ⟨ho', ht'⟩ := hν
    have hlaw := tsum_bitsBody ha0 hp0 ht0 ho0 hap hat hpt hao hpo hto ν
    rcases supp_two _ _ _ hlaw ν' hν' with rfl | rfl <;>
    · have h0 : ν 0 ≠ 0 := by simpa using htst
      refine ⟨⟨by simp [ho', hpo.symm, hao.symm, hto.symm, ho0], by simp [hpt.symm, hat.symm, ht0]⟩,
        by simp [ho']; omega, ?_⟩
      have hp := size_le_msz ν p
      have ha := size_le_msz ν a
      have h00 := size_le_msz ν 0
      have key : ∀ c : ℕ, c ≤ 1 → msz (Function.update (Function.update (Function.update (Function.update ν t 0) a
          (ν a + c * ν p)) p (ν p + ν p)) 0 (ν 0 - ν o)) ≤ msz ν + 1 := by
        intro c hc
        refine (msz_update_le _ _ _).trans (max_le ((msz_update_le _ _ _).trans (max_le ((msz_update_le _ _ _).trans
          (max_le ((msz_update_le _ _ _).trans (max_le (by omega) (by simp))) ?_)) ?_)) ?_)
        · exact size_add_le' _ _ _ ha ((Nat.size_le_size (by nlinarith : c * ν p ≤ ν p)).trans hp)
        · exact size_add_le' _ _ _ hp hp
        · exact (Nat.size_le_size (Nat.sub_le _ _)).trans (h00.trans (by omega))
      have e0 : ∀ c : ℕ, Function.update (Function.update (Function.update (Function.update ν t 0) a
          (ν a + c * ν p)) p (ν p + ν p)) 0 (ν 0 - ν o) 0 = ν 0 - 1 := by intro c; simp [ho']
      first
        | (have := key 0 (by omega); have := e0 0; omega)
        | (have := key 1 (by omega); have := e0 1; omega)

end Bits




end

end RM

end RegularSampling
