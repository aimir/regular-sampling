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

end Bits



end

end RM

end RegularSampling
