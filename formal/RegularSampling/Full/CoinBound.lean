/-
  The bias programs' resources: bounds of the form `K (n + 2)^E (c (j + 1))^D`.

  `RB D f`: `f n j c ≤ K (n + 2)^E (c (j + 1))^D` for `1 ≤ c`, closed under sums, products and powers; `n`-only
  polynomials have `D = 0`. `mstF`: the input-dependent quantities of an `F_p` input (the offset `κ`, the fraction's
  sizes, `q`'s value exponent, `F_p`'s operation count at the array bound `LfI`), polynomial with a uniform degree in
  the precision (`poly_mstF`).
-/
import RegularSampling.Full.CoinRun
import RegularSampling.Full.BaseLeaf
import RegularSampling.Full.FBCostPoly

namespace RegularSampling

namespace FullParams

open RM RM.Comp Num

noncomputable section

/-! ### Bounds in `n` and `c (j + 1)` -/

/-- `f ≤ K (n + 2)^E (c (j + 1))^D` whenever `1 ≤ c`. -/
def RB (D : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ K E : ℕ, ∀ n j c, 1 ≤ c → f n j c ≤ K * (n + 2) ^ E * (c * (j + 1)) ^ D

namespace RB

theorem T_pos {j c : ℕ} (hc : 1 ≤ c) : 1 ≤ c * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)

theorem mono {D D' : ℕ} {f : ℕ → ℕ → ℕ → ℕ} (h : RB D f) (hD : D ≤ D') : RB D' f := by
  obtain ⟨K, E, hK⟩ := h
  refine ⟨K, E, fun n j c hc => (hK n j c hc).trans (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.pow_le_pow_right (T_pos hc) hD

theorem le {D : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (hg : RB D g) (h : ∀ n j c, 1 ≤ c → f n j c ≤ g n j c) : RB D f := by
  obtain ⟨K, E, hK⟩ := hg
  exact ⟨K, E, fun n j c hc => (h n j c hc).trans (hK n j c hc)⟩

theorem const (k : ℕ) : RB 0 (fun _ _ _ => k) := ⟨k, 0, fun n j c _ => by simp⟩

theorem ofN {g : ℕ → ℕ} (hg : PolyBdN g) : RB 0 (fun n _ _ => g n) := by
  obtain ⟨C, p, hC⟩ := hg
  exact ⟨C, p, fun n j c _ => by simpa using hC n⟩

theorem j1 : RB 1 (fun _ j _ => j + 1) :=
  ⟨1, 0, fun n j c hc => by simp only [pow_zero, mul_one, one_mul, pow_one]; exact Nat.le_mul_of_pos_left _ hc⟩

theorem c1 : RB 1 (fun _ _ c => c) :=
  ⟨1, 0, fun n j c hc => by simp only [pow_zero, mul_one, one_mul, pow_one]; exact Nat.le_mul_of_pos_right _ (by omega)⟩

theorem add {D : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (hf : RB D f) (hg : RB D g) : RB D (fun n j c => f n j c + g n j c) := by
  obtain ⟨K₁, E₁, h₁⟩ := hf
  obtain ⟨K₂, E₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, E₁ + E₂, fun n j c hc => ?_⟩
  have a1 : (n + 2) ^ E₁ ≤ (n + 2) ^ (E₁ + E₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have a2 : (n + 2) ^ E₂ ≤ (n + 2) ^ (E₁ + E₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have b1 := Nat.mul_le_mul_right ((c * (j + 1)) ^ D) (Nat.mul_le_mul_left K₁ a1)
  have b2 := Nat.mul_le_mul_right ((c * (j + 1)) ^ D) (Nat.mul_le_mul_left K₂ a2)
  calc f n j c + g n j c ≤ K₁ * (n + 2) ^ E₁ * (c * (j + 1)) ^ D + K₂ * (n + 2) ^ E₂ * (c * (j + 1)) ^ D :=
        Nat.add_le_add (h₁ n j c hc) (h₂ n j c hc)
    _ ≤ K₁ * (n + 2) ^ (E₁ + E₂) * (c * (j + 1)) ^ D + K₂ * (n + 2) ^ (E₁ + E₂) * (c * (j + 1)) ^ D :=
        Nat.add_le_add b1 b2
    _ = _ := by ring

theorem mul {D₁ D₂ : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (hf : RB D₁ f) (hg : RB D₂ g) :
    RB (D₁ + D₂) (fun n j c => f n j c * g n j c) := by
  obtain ⟨K₁, E₁, h₁⟩ := hf
  obtain ⟨K₂, E₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, E₁ + E₂, fun n j c hc => ?_⟩
  calc f n j c * g n j c ≤ (K₁ * (n + 2) ^ E₁ * (c * (j + 1)) ^ D₁) * (K₂ * (n + 2) ^ E₂ * (c * (j + 1)) ^ D₂) :=
        Nat.mul_le_mul (h₁ n j c hc) (h₂ n j c hc)
    _ = _ := by ring

theorem pow {D : ℕ} {f : ℕ → ℕ → ℕ → ℕ} (hf : RB D f) (k : ℕ) : RB (D * k) (fun n j c => f n j c ^ k) := by
  obtain ⟨K, E, h⟩ := hf
  refine ⟨K ^ k, E * k, fun n j c hc => ?_⟩
  calc f n j c ^ k ≤ (K * (n + 2) ^ E * (c * (j + 1)) ^ D) ^ k := Nat.pow_le_pow_left (h n j c hc) k
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]

theorem jpow6 (D : ℕ) : RB D (fun _ j _ => (j + 6) ^ D) := by
  refine ⟨6 ^ D, 0, fun n j c hc => ?_⟩
  have h1 : j + 6 ≤ 6 * (c * (j + 1)) := by nlinarith
  calc (j + 6) ^ D ≤ (6 * (c * (j + 1))) ^ D := Nat.pow_le_pow_left h1 D
    _ = _ := by rw [mul_pow]; ring

/-- The value at `c = 1`: a bound in `n` and `j + 1`. -/
theorem at_one {D : ℕ} {f : ℕ → ℕ → ℕ → ℕ} (hf : RB D f) :
    ∃ K E : ℕ, ∀ n j, f n j 1 ≤ K * (n + 2) ^ E * (j + 1) ^ D := by
  obtain ⟨K, E, h⟩ := hf
  exact ⟨K, E, fun n j => by simpa using h n j 1 le_rfl⟩

end RB

/-! ### The inputs' quantities -/

/-- The input-dependent quantities behind the requirements and the operation count: the offset, the fraction's
sizes, `q`'s value exponent and `F_p`'s operation count. -/
def mstF (I : HL.FpIn) : ℕ := I.κ + Nat.size I.Fn + Nat.size I.Fd + qμ I + HL.fpS I I.Kf (LfI I)

theorem poly_LfI : HL.PolyI 64 62 LfI := by
  refine ((((HL.PolyI.n.add (HL.PolyI.const 1)).add (HL.PolyI.n.mul HL.PolyI.n)).add
    (HL.PolyI.const (62 * 64 * (62 * 64) + HL.twoPow (62 * 64) + 64 * (64 + 3) + 62 * 64 + 62 + 2)))).mono
    fun _ _ _ _ I hI => ?_
  obtain ⟨-, -, -, h3, h4, -⟩ := hI
  unfold LfI; rw [h3, h4]; omega

theorem LfI_pos : ∀ c₀ c₁ p₀ C I, HL.FixI c₀ c₁ p₀ 64 62 C I → 1 ≤ LfI I := fun _ _ _ _ I _ => by
  unfold LfI; omega

theorem poly_sizeFn : HL.PolyI 64 62 (fun I => Nat.size I.Fn) := by
  refine (HL.PolyI.size_mul (HL.PolyI.size_mul (HL.PolyI.size_mul (HL.PolyI.size_const 2) HL.poly_Mn) HL.poly_En)
    (HL.PolyI.size_mul HL.poly_Vd (HL.PolyI.size_two_pow HL.poly_P0))).mono fun _ _ _ _ I _ => ?_
  exact le_rfl

theorem poly_sizeFd : HL.PolyI 64 62 (fun I => Nat.size I.Fd) := by
  refine (HL.PolyI.size_mul (HL.PolyI.size_mul HL.poly_Md HL.poly_Ed)
    (HL.PolyI.size_mul (HL.PolyI.size_mul HL.poly_Vn HL.poly_Vd)
      (HL.PolyI.size_pow (HL.PolyI.size_const 4) HL.poly_P0))).mono fun _ _ _ _ I _ => ?_
  show Nat.size (I.Md * I.Ed * Nat.sqrt (I.Vn * I.Vd * 4 ^ I.P0)) ≤ Nat.size (I.Md * I.Ed * (I.Vn * I.Vd * 4 ^ I.P0))
  exact Nat.size_le_size (Nat.mul_le_mul_left _ (Nat.sqrt_le_self _))

theorem poly_qμ : HL.PolyI 64 62 qμ :=
  ((((HL.PolyI.n.mul HL.poly_Ew).add HL.poly_Ew).add HL.PolyI.n).add (HL.PolyI.const 5)).mono
    fun _ _ _ _ I _ => le_rfl

theorem poly_mstF : HL.PolyI 64 62 mstF :=
  ((((HL.poly_κ.add poly_sizeFn).add poly_sizeFd).add poly_qμ).add (HL.poly_fpS poly_LfI LfI_pos)).mono
    fun _ _ _ _ I _ => le_rfl

/-! ### The uniform degrees of the combination expressions -/

/-- The combination expressions' `WA` degree (independent of the constants). -/
def dW : ℕ := (HL.xGNE 1 1).dgA + (HL.xGDE 1 1).dgA + (HL.xFNE 1).dgA + (HL.xFDE 1).dgA + HL.rndE.dgA

/-- The combination expressions' operation-count degree. -/
def dK : ℕ := (HL.xGNE 1 1).dk + (HL.xGDE 1 1).dk + (HL.xFNE 1).dk + (HL.xFDE 1).dk + HL.rndE.dk

theorem dgA_xGNE (a b : ℕ) : (HL.xGNE a b).dgA = (HL.xGNE 1 1).dgA := rfl
theorem dgA_xGDE (a b : ℕ) : (HL.xGDE a b).dgA = (HL.xGDE 1 1).dgA := rfl
theorem dgA_xFNE (a : ℕ) : (HL.xFNE a).dgA = (HL.xFNE 1).dgA := rfl
theorem dgA_xFDE (a : ℕ) : (HL.xFDE a).dgA = (HL.xFDE 1).dgA := rfl
theorem dk_xGNE (a b : ℕ) : (HL.xGNE a b).dk = (HL.xGNE 1 1).dk := rfl
theorem dk_xGDE (a b : ℕ) : (HL.xGDE a b).dk = (HL.xGDE 1 1).dk := rfl
theorem dk_xFNE (a : ℕ) : (HL.xFNE a).dk = (HL.xFNE 1).dk := rfl
theorem dk_xFDE (a : ℕ) : (HL.xFDE a).dk = (HL.xFDE 1).dk := rfl

/-! ### Polynomial helpers -/

theorem cb_mono {a b : ℕ} {K K' L L' : ℕ} (hK : K ≤ K') (hL : L ≤ L') : ∀ e : HL.Ex a b, e.cb K L ≤ e.cb K' L'
  | .c _ | .v _ | .l _ => le_rfl
  | .get _ i => by simp only [HL.Ex.cb]; have := cb_mono hK hL i; omega
  | .op _ e₁ e₂ => by simp only [HL.Ex.cb]; have := cb_mono hK hL e₁; have := cb_mono hK hL e₂; omega
  | .ite d e₁ e₂ => by
    simp only [HL.Ex.cb]; have := cb_mono hK hL d
    have := max_le_max (cb_mono hK hL e₁) (cb_mono hK hL e₂); omega
  | .fold _ _ n e => by
    simp only [HL.Ex.cb]; have := cb_mono hK hL n
    have := Nat.mul_le_mul hK (Nat.add_le_add_right (cb_mono hK hL e) 92); omega
  | .iter c₀ n e => by
    simp only [HL.Ex.cb]; have := cb_mono hK hL c₀; have := cb_mono hK hL n
    have := Nat.mul_le_mul hK (Nat.add_le_add_right (cb_mono hK hL e) 92); omega
  | .lett e₁ e₂ => by simp only [HL.Ex.cb]; have := cb_mono hK hL e₁; have := cb_mono hK hL e₂; omega

theorem pbn_cb {a b : ℕ} (e : HL.Ex a b) {f g : ℕ → ℕ} (hf : PolyBdN f) (hg : PolyBdN g) :
    PolyBdN (fun n => e.cb (f n) (g n)) := by
  have h : PolyBdN (fun n => e.cb 1 1 * (f n + 1) ^ e.dk * (g n + 1)) := by polybd
  exact h.mono fun n => (cb_mono (Nat.le_succ _) (Nat.le_succ _) e).trans (HL.Ex.cb_le (by omega) (by omega) e)

theorem pbn_WA {a b : ℕ} (e : HL.Ex a b) {f : ℕ → ℕ} (hf : PolyBdN f) (h1 : ∀ n, 1 ≤ f n) :
    PolyBdN (fun n => e.WA (f n)) := by
  have h : PolyBdN (fun n => e.WA 1 * f n ^ e.dgA) := by polybd
  exact h.mono fun n => HL.Ex.WA_le (h1 n) e

theorem pbn_sumWA {a b : ℕ} {f : ℕ → ℕ} (hf : PolyBdN f) (h1 : ∀ n, 1 ≤ f n) :
    ∀ l : List (HL.Ex a b), PolyBdN (fun n => (l.map fun e => e.WA (f n)).sum)
  | [] => by simpa using PolyBdN.const 0
  | e :: l => by simpa using (pbn_WA e hf h1).add (pbn_sumWA hf h1 l)

/-- `PolyBdN` closure with operation counts of fixed expressions. -/
macro "polybd'" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible exact PolyBdN.id
  | with_reducible exact PolyBdN.const _
  | with_reducible refine PolyBdN.add ?_ ?_
  | with_reducible refine PolyBdN.mul ?_ ?_
  | with_reducible refine PolyBdN.pow ?_ _
  | refine pbn_cb _ ?_ ?_))

theorem Lst_eq (n : ℕ) : Lst n = n + 1 + n * n + (62 * 64 * (62 * 64) + HL.twoPow (62 * 64) + 64 * (64 + 3) +
    62 * 64 + 62 + 2) := by
  unfold Lst LfI; dsimp only; omega

theorem pbn_Lst : PolyBdN Lst := by
  have h : PolyBdN (fun n => n + 1 + n * n + (62 * 64 * (62 * 64) + HL.twoPow (62 * 64) + 64 * (64 + 3) +
      62 * 64 + 62 + 2)) := by polybd
  exact h.mono fun n => (Lst_eq n).le

theorem one_le_Lst (n : ℕ) : 1 ≤ Lst n := by rw [Lst_eq]; omega

theorem pbn_fbBnd : PolyBdN HL.fbBnd := by
  show PolyBdN (fun N => (N + 1) ^ 6 + 8); polybd

/-! ### The explicit bounds -/

section Bounds

variable (Θ : FullParams)

/-- The inputs' quantities' bound. -/
def Mb (K₀ E₀ D₀ n j : ℕ) : ℕ := K₀ * (n + 1) ^ E₀ * (j + 6) ^ D₀

/-- The `n`-only offset requirements. -/
def Rn (n : ℕ) : ℕ := n * n + 3 + kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n + kap (Θ.setK.S + 4) n + fbReq n + vReq n

/-- `q`'s factor of its offset requirement. -/
def Qn (n : ℕ) : ℕ := HL.kQE.WA (n + 1) + HL.pQE.WA (n + 1) + HL.eQE.WA (n + 1) + HL.cQE.WA (n + 1) +
  HL.nQE.WA (n + 1) + HL.dQE.WA (n + 1)

/-- The `n`-only part of the values' sizes: `K_m` (`kz`), `B̃` (`bz`), `c_FB`, `c_FB′` (`fz`). -/
def kz (n : ℕ) : ℕ := Nat.size (HL.kfB (qn Θ.cp) (qd Θ.cp) n ^ n)
def bz (n : ℕ) : ℕ := Nat.size (Θ.setK.bn * 3 ^ (Θ.setK.cen * n * n + 1)) + Nat.size Θ.setK.bd
def fz (n : ℕ) : ℕ := Nat.size (HL.fbBig n)

def Cn (n : ℕ) : ℕ := 4 * Θ.kz n + 2 * Θ.bz n + 2 * fz n + Nat.size (qn Θ.Γ) + Nat.size (qd Θ.Γ) + n * n + 30

/-- The combination expressions' factors. -/
def Wj (j : ℕ) : ℕ := (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).WA (j + 1) + (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).WA (j + 1) +
  (HL.xFNE (qd Θ.Γ)).WA (j + 1) + (HL.xFDE (qn Θ.Γ)).WA (j + 1) + HL.rndE.WA (j + 1)

/-- **The offset requirements' bound.** -/
def Gκ (K₀ E₀ D₀ n j : ℕ) : ℕ :=
  Mb K₀ E₀ D₀ n j + Θ.Rn n + Mb K₀ E₀ D₀ n j * Qn n +
    (9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) * Θ.Wj j + j + 6

/-- The `n`-only part of the coins' HL operation counts. -/
def SGn (n : ℕ) : ℕ :=
  (HL.pE.cb 0 (Lst n) + 80) + HL.cpsS HL.loadV + HL.parseS (Lst n) n + HL.qblS (n + 1) (Lst n) +
    HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) (Lst n) + HL.cpsS HL.saveV + HL.cpsS HL.loadT +
    ((.c 0 : HL.EC).cb 0 (Lst n) + 80) + HL.setSB (Lst n) n (Θ.setK.cen * n * n + 1) Θ.setK.bd + HL.cpsS HL.saveT +
    (HL.isFE.cb 0 (Lst n) + 80) + (HL.isHE.cb 0 (Lst n) + 80) +
    (30 + HL.cpsS HL.loadC + ((.c 0 : HL.EC).cb 0 (Lst n) + 80) + HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) (Lst n) +
      HL.cpsS HL.saveC) +
    (30 + HL.cpsS HL.loadH + ((.c 0 : HL.EC).cb 0 (Lst n) + 80) + (HL.parseS (Lst n) n +
      HL.fbCS (HL.fbBnd n) (Lst n)) + HL.cpsS [(120, 51), (121, 52)] + HL.cpsS [(120, 49), (121, 50)]) +
    (HL.cpsS HL.loadH + ((.c 0 : HL.EC).cb 0 (Lst n) + 80) + HL.vlS (n + 1) (Lst n) n +
      HL.cpsS [(120, 57), (121, 58)]) +
    HL.cpsS HL.loadB + HL.cpsS [(128, 20)] + 240

/-- The `j`-dependent part of the coins' HL operation counts. -/
def SGj (n j : ℕ) : ℕ :=
  (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).cb (j + 1) (Lst n) + (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).cb (j + 1) (Lst n) +
    (HL.xFNE (qd Θ.Γ)).cb (j + 1) (Lst n) + (HL.xFDE (qn Θ.Γ)).cb (j + 1) (Lst n) + HL.rndE.cb (j + 1) (Lst n)

end Bounds

/-! ### The bounds at a node -/

section Node

variable (Θ : FullParams)

theorem kK_le' (K : HL.SetK) {n d m : ℕ} (hd : d ≤ n) (hm : m ≤ n) : HL.kK K n d m ≤ K.cen * n * n + 1 := by
  unfold HL.kK
  rcases Nat.eq_zero_or_pos (K.ced * (n - 1)) with h0 | h0
  · rw [h0, Nat.div_zero]; omega
  · apply Nat.div_le_of_le_mul
    have h1 : K.cen * n * n ≤ K.ced * (n - 1) * (K.cen * n * n) := Nat.le_mul_of_pos_left _ h0
    have h2 : d * (m - 1) ≤ n * n := Nat.mul_le_mul hd ((Nat.sub_le m 1).trans hm)
    have h3 : K.cen * (d * (m - 1)) ≤ K.cen * n * n := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The parent's input quantities at a coin. -/
theorem fpS_par (hΘ : Θ.Supported) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) :
    mstF (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j) ≤ Mb K₀ E₀ D₀ n j :=
  hM _ ⟨rfl, rfl, rfl, rfl, rfl,
    Θ.nodeI_inp hΘ hc.h2 hc.hne hc.hvis hc.hform hc₀ hK (RegNode.exposed (Θ.rule d) v h).2 (j + 5)⟩

/-- A formula child's input quantities at a coin. -/
theorem fpS_chi (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ)
    (h3 : 3 < tcC Θ d v (RegNode.exposed (Θ.rule d) v h) S) :
    mstF (cI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) ≤ Mb K₀ E₀ D₀ n j := by
  have hn : 0 < n := by have := (RegNode.exposed (Θ.rule d) v h).2; omega
  exact hM _ ⟨rfl, rfl, rfl, rfl, rfl,
    Θ.nodeI_inp hΘ hc.h2 hc.hne (hc.child_vis Θ hex) (isFormula_of_tyCode h3) hc₀ hK hn (j + 5)⟩

theorem fpS_le_mst (I : HL.FpIn) {n : ℕ} (hI : LfI I = Lst n) : HL.fpS I I.Kf (Lst n) ≤ mstF I := by
  unfold mstF; rw [hI]; omega

theorem stG_le (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) :
    stG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j (Lst n) ≤
      Θ.SGn n + 2 * Mb K₀ E₀ D₀ n j + Θ.SGj n j := by
  have hP : HL.fpS (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j)
      (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).Kf (Lst n) ≤ Mb K₀ E₀ D₀ n j :=
    (fpS_le_mst _ (LfI_node c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) (j + 5))).trans
      (Θ.fpS_par hΘ hc₀ hK hM hc j)
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hdn : d ≤ n := by have := hc.h2; omega
  have hC : (if 3 < tcC Θ d v u S then HL.fpS (cI c₀ c₁ p₀ d v u S j) (cI c₀ c₁ p₀ d v u S j).Kf (Lst n) +
      HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) (Lst n) else 0) ≤
      Mb K₀ E₀ D₀ n j + HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) (Lst n) := by
    split_ifs with h3
    · have h4 : HL.fpS (cI c₀ c₁ p₀ d v u S j) (cI c₀ c₁ p₀ d v u S j).Kf (Lst n) ≤ Mb K₀ E₀ D₀ n j :=
        (fpS_le_mst _ (LfI_node c₀ c₁ p₀ d (v.expose u S) 0 (j + 5))).trans (Θ.fpS_chi hΘ hex hc₀ hK hM hc j h3)
      omega
    · omega
  have hk := kK_le' Θ.setK hdn (HL.resL_len_le (encE v.E) n)
  have e1 : HL.parseS (Lst n) (pI c₀ c₁ p₀ d v u j).n = HL.parseS (Lst n) n := rfl
  have e2 : HL.qblS (qK (pI c₀ c₁ p₀ d v u j)) (Lst n) = HL.qblS (n + 1) (Lst n) := rfl
  have e3 : HL.kK Θ.setK n d (HL.mS n (encE v.E)) = HL.kK Θ.setK n d (resL (encE v.E) n).length := rfl
  have hmax : ∀ a b c : ℕ, max a (30 + max b c) ≤ a + 30 + b + c := fun a b c => by omega
  have hX := hmax (HL.cpsS HL.loadC + (((.c 0 : HL.EC).cb 0 (Lst n) + 80) + ((if 3 < tcC Θ d v u S then
      HL.fpS (cI c₀ c₁ p₀ d v u S j) (cI c₀ c₁ p₀ d v u S j).Kf (Lst n) + HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) (Lst n)
      else 0) + HL.cpsS HL.saveC)))
    (HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 (Lst n) + 80) + ((HL.parseS (Lst n) n + HL.fbCS (HL.fbBnd n) (Lst n)) +
      HL.cpsS [(120, 51), (121, 52)])))
    (HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 (Lst n) + 80) + (HL.vlS (n + 1) (Lst n) n + HL.cpsS [(120, 57), (121, 58)])))
  unfold stG HL.vS SGn SGj
  unfold HL.setSB
  generalize (max _ _ : ℕ) = M at hX ⊢
  omega

theorem stF_le (hΘ : Θ.Supported) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) :
    stF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j (Lst n) ≤
      Θ.SGn n + 2 * Mb K₀ E₀ D₀ n j + Θ.SGj n j := by
  have hP : HL.fpS (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j)
      (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).Kf (Lst n) ≤ Mb K₀ E₀ D₀ n j :=
    (fpS_le_mst _ (LfI_node c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) (j + 5))).trans
      (Θ.fpS_par hΘ hc₀ hK hM hc j)
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hdn : d ≤ n := by have := hc.h2; omega
  have hk := kK_le' Θ.setK hdn (HL.resL_len_le (encE v.E) n)
  have e1 : HL.parseS (Lst n) (pI c₀ c₁ p₀ d v u j).n = HL.parseS (Lst n) n := rfl
  have e2 : HL.qblS (qK (pI c₀ c₁ p₀ d v u j)) (Lst n) = HL.qblS (n + 1) (Lst n) := rfl
  have e3 : HL.kK Θ.setK n d (HL.mS n (encE v.E)) = HL.kK Θ.setK n d (resL (encE v.E) n).length := rfl
  unfold stF HL.vS SGn SGj
  unfold HL.setSB
  omega

/-- At a BASE-type child the declared size is `8^m (m + 1)^4`. -/
theorem coinSize_base {n : ℕ} (d : ℕ) (c : RegNode n) (h : tyCode (Θ.nodeType d c) < 2) :
    Θ.coinSize d c = 8 ^ c.m * (c.m + 1) ^ 4 := by
  unfold coinSize
  cases ht : Θ.nodeType d c <;> simp_all [tyCode, baseWork]

theorem preSteps_le (w : ℕ) (Sp : Polynomial ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) :
    preSteps w Θ Sp d v u S ≤
      2 * Sp.eval n + chS n + 6 * w + 400 + 100000 * ((n + 1) * Θ.coinSize d (v.expose u S)) ^ 6 := by
  have hcnt : cntS n (encE (v.expose u S).E) (tyCode (Θ.nodeType d (v.expose u S))) ≤
      100000 * ((n + 1) * Θ.coinSize d (v.expose u S)) ^ 6 + 205 := by
    unfold cntS
    split_ifs with h
    · rw [show setM (encE (v.expose u S).E) n = (v.expose u S).m from mOf_enc _, Θ.coinSize_base d _ h]
      set m := (v.expose u S).m
      have h8 : 1 ≤ 8 ^ m := Nat.one_le_pow _ _ (by norm_num)
      have h4 : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      set c := 8 ^ m * (m + 1) ^ 4 with hc
      have hc8 : 8 ^ m ≤ c := Nat.le_mul_of_pos_right _ (by omega)
      have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
      have h28 : 2 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have h48 : 4 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m
      have hc1 : 1 ≤ c := by omega
      have hu : c ≤ (n + 1) * c := Nat.le_mul_of_pos_left _ (by omega)
      have hnu : n ≤ (n + 1) * c := le_trans (by omega) (Nat.le_mul_of_pos_right _ hc1)
      have huu : (n + 1) * c ≤ (n + 1) * c * ((n + 1) * c) := Nat.le_mul_of_pos_right _ (by omega)
      have := SPre_le (n := n) (m := m) (u := (n + 1) * c) (by omega) (by omega) hnu (by omega) (by omega)
      omega
    · omega
  unfold preSteps
  omega

theorem VB_le {n : ℕ} (d : ℕ) (c : RegNode n) (h : tyCode (Θ.nodeType d c) < 2) :
    Nat.size (VB n (setM (encE c.E) n)) ≤ (n + 9) ^ 4 * Θ.coinSize d c := by
  rw [Θ.coinSize_base d c h]
  have hm : setM (encE c.E) n = c.m := mOf_enc c
  unfold VB
  rw [Nat.size_pow, hm]
  have h1 : (n + 8) ^ 4 + 1 ≤ (n + 9) ^ 4 := by
    have : (n + 8) ^ 4 < (n + 9) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have h2 : 1 ≤ 4 ^ c.m := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 4 ^ c.m ≤ 8 ^ c.m * (c.m + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc (n + 8) ^ 4 * 4 ^ c.m + 1 ≤ ((n + 8) ^ 4 + 1) * 4 ^ c.m := by nlinarith
    _ ≤ (n + 9) ^ 4 * 4 ^ c.m := Nat.mul_le_mul_right _ h1
    _ ≤ _ := Nat.mul_le_mul_left _ h3

/-! ### The values' sizes -/

theorem q_sizes {cl : List ℕ} {rv wt : ℕ → ℕ} {S K μ L : ℕ} (B : HL.QB cl rv wt S K μ L) :
    Nat.size (HL.qNv cl rv wt S) ≤ 2 * μ + 5 ∧ Nat.size (HL.qDv cl rv wt S) ≤ 2 * μ + 5 := by
  have hP := B.hPμ; have hE := B.hEμ; have hC := B.hCμ
  have h2 : (2 : ℕ) ^ (2 * μ + 5) = 32 * (2 ^ μ * 2 ^ μ) := by
    rw [show 2 * μ + 5 = μ + μ + 5 by ring, pow_add, pow_add]; ring
  have hPC := Nat.mul_le_mul hP hC
  have hEC := Nat.mul_le_mul hE hC
  have h1 : 1 ≤ 2 ^ μ := Nat.one_le_two_pow
  have h11 : 1 ≤ 2 ^ μ * 2 ^ μ := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨Nat.size_le.2 ?_, Nat.size_le.2 ?_⟩
  · unfold HL.qNv; rw [h2]; nlinarith
  · unfold HL.qDv; rw [h2]; nlinarith

theorem k_sizes (a b m₁ : ℕ) {m n : ℕ} (hm : m ≤ n) :
    Nat.size (HL.kN a b m₁ m).natAbs ≤ Nat.size (HL.kfB a b n ^ n) ∧
      Nat.size (HL.kD a b m₁ m).natAbs ≤ Nat.size (HL.kfB a b n ^ n) := by
  obtain ⟨h1, h2⟩ := HL.k_abs_le (a := a) (b := b) (m₁ := m₁) hm
  have e1 : (((HL.kN a b m₁ m).natAbs : ℕ) : ℤ) ≤ ((HL.kfB a b n ^ n : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact h1
  have e2 : (((HL.kD a b m₁ m).natAbs : ℕ) : ℤ) ≤ ((HL.kfB a b n ^ n : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact h2
  exact ⟨Nat.size_le_size (by exact_mod_cast e1), Nat.size_le_size (by exact_mod_cast e2)⟩

theorem vldV_abs (n d E A : ℕ) : (HL.vldV n d E A).natAbs ≤ 1 := by
  have h0 : 0 ≤ HL.vldV n d E A := Finset.prod_nonneg fun q _ => by split_ifs <;> norm_num
  have h1 : HL.vldV n d E A ≤ 1 := Finset.prod_le_one₀ (fun q _ => by split_ifs <;> norm_num)
    (fun q _ => by split_ifs <;> norm_num)
  omega

theorem size_le_one_of {x : ℕ} (h : x ≤ 1) : Nat.size x ≤ 1 := Nat.size_le.2 (by omega)

/-- The parent's values' sizes. -/
theorem a_sizes (hΘ : Θ.Supported) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m))
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) :
    ∑ i : Fin 6, Nat.size (cvA Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j i).natAbs ≤
      4 * mstF (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j) + 10 + 2 * Θ.kz n := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  set I := pI c₀ c₁ p₀ d v u j with hI
  have H : I.Inp Θ.formC := Θ.nodeI_inp hΘ hc.h2 hc.hne hc.hvis hc.hform hc₀ hK u.2 (j + 5)
  obtain ⟨q1, q2⟩ := q_sizes (qB_node H (S := encE S) (L := n + 1) (encE_lt S) (by show n < n + 1; omega))
  have hm : I.m ≤ n := HL.resL_len_le _ _
  obtain ⟨k1, k2⟩ := k_sizes (qn Θ.cp) (qd Θ.cp) Θ.m₁ hm
  have hmst : Nat.size I.Fn + Nat.size I.Fd + qμ I ≤ mstF I := by unfold mstF; omega
  have hmst' : qμ I ≤ mstF I := by unfold mstF; omega
  rw [Fin.sum_univ_six]
  show Nat.size I.Fn + Nat.size I.Fd + Nat.size (HL.qNv (HL.clL I.n I.d I.E I.A I.u) (HL.resR I.E I.n) I.w (encE S)) +
    Nat.size (HL.qDv (HL.clL I.n I.d I.E I.A I.u) (HL.resR I.E I.n) I.w (encE S)) +
    Nat.size (HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m).natAbs + Nat.size (HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m).natAbs ≤ _
  unfold kz
  omega

/-- `B̃`'s sizes. -/
theorem b_sizes {n d : ℕ} (v : RegNode n) (hdn : d ≤ n) :
    ∑ i : Fin 2, Nat.size (cvB Θ d v i).natAbs ≤ Θ.bz n := by
  rw [Fin.sum_univ_two]
  have hk := kK_le' Θ.setK hdn (HL.resL_len_le (encE v.E) n)
  have ht : HL.tS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) ≤ 3 ^ (Θ.setK.cen * n * n + 1) := by
    unfold HL.tS
    split_ifs
    · exact Nat.pow_le_pow_right (by norm_num) hk
    · exact Nat.one_le_pow _ _ (by norm_num)
  show Nat.size (Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) /
      HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v)) +
    Nat.size (Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v)) ≤ _
  unfold bz
  exact Nat.add_le_add (Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ht)))
    (Nat.size_le_size (Nat.div_le_self _ _))

/-- The generic coin's child values' sizes. -/
theorem cG_sizes (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) :
    ∑ i : Fin 4, Nat.size (cvC Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j i).natAbs ≤
      Mb K₀ E₀ D₀ n j + 2 * Θ.kz n + 2 * fz n + 1 := by
  have hdn : d ≤ n := by have := hc.h2; omega
  have hmst := Θ.fpS_chi hΘ hex hc₀ hK hM hc j
  set u := RegNode.exposed (Θ.rule d) v h with hu
  rw [Fin.sum_univ_four]
  have hm' : (resL (encE (v.expose u S).E) n).length ≤ n := HL.resL_len_le _ _
  obtain ⟨f1, f2, f3, f4⟩ := HL.fb_vals_le (N := n) (ys := cys d v u S) hm'
    (fun p _ => (rdY_le _ _ _ _ _).trans hdn)
  unfold cvC
  split_ifs with h3 h3'
  · have hI := hmst h3
    have hm : (cI c₀ c₁ p₀ d v u S j).m ≤ n := HL.resL_len_le _ _
    obtain ⟨k1, k2⟩ := k_sizes (qn Θ.cp) (qd Θ.cp) Θ.m₁ hm
    have : Nat.size (cI c₀ c₁ p₀ d v u S j).Fn + Nat.size (cI c₀ c₁ p₀ d v u S j).Fd ≤
        mstF (cI c₀ c₁ p₀ d v u S j) := by unfold mstF; omega
    show Nat.size (cI c₀ c₁ p₀ d v u S j).Fn + Nat.size (cI c₀ c₁ p₀ d v u S j).Fd +
      Nat.size (HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m).natAbs +
      Nat.size (HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m).natAbs ≤ _
    unfold kz; omega
  · show Nat.size (HL.fbNp (resL (encE (v.expose u S).E) n).length (cys d v u S)) +
      Nat.size (HL.fbDp (resL (encE (v.expose u S).E) n).length (cys d v u S)) +
      Nat.size 0 + Nat.size 0 ≤ _
    have := Nat.size_le_size f3; have := Nat.size_le_size f4
    unfold fz; simp only [Nat.size_zero]; omega
  · show Nat.size (HL.vldV n d (encE (v.expose u S).E) (encA (v.expose u S).A)).natAbs + Nat.size 0 + Nat.size 0 +
      Nat.size 0 ≤ _
    have := size_le_one_of (vldV_abs n d (encE (v.expose u S).E) (encA (v.expose u S).A))
    simp only [Nat.size_zero]; omega

/-- The FB coin's child values' sizes. -/
theorem cF_sizes {n d : ℕ} (hdn : d ≤ n) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) :
    ∑ i : Fin 4, Nat.size (cvCF d v u S i).natAbs ≤ 2 * fz n := by
  rw [Fin.sum_univ_four]
  have hm' : (resL (encE (v.expose u S).E) n).length ≤ n := HL.resL_len_le _ _
  obtain ⟨f1, f2, f3, f4⟩ := HL.fb_vals_le (N := n) (ys := cys d v u S) hm'
    (fun p _ => (rdY_le _ _ _ _ _).trans hdn)
  show Nat.size (HL.fbN (resL (encE (v.expose u S).E) n).length (cys d v u S)) +
    Nat.size (HL.fbD (resL (encE (v.expose u S).E) n).length (cys d v u S)) +
    Nat.size 0 + Nat.size 0 ≤ _
  have := Nat.size_le_size f1; have := Nat.size_le_size f2
  unfold fz; simp only [Nat.size_zero]; omega

/-- The remaining sizes of the values. -/
theorem rest_sizes {n d : ℕ} (c : RegNode n) (t j : ℕ) (ht : t ≤ 5) :
    Nat.size t + Nat.size (ncV n d c t) + Nat.size j ≤ 3 + (n * n + 1) + j := by
  have h1 : Nat.size t ≤ 3 := Nat.size_le.2 (by omega)
  have h2 : Nat.size (ncV n d c t) ≤ n * n + 1 := by
    refine Nat.size_le.2 ?_
    unfold ncV; split_ifs
    · exact lkV_lt _ _ _ _
    · exact Nat.two_pow_pos _
  have h3 := HL.size_le_self j
  omega

theorem reqG_of (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (j : ℕ) {κ : ℕ} (hκ : Θ.Gκ K₀ E₀ D₀ n j < κ) :
    ReqG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j κ (Lst n) := by
  have hdn : d ≤ n := by have := hc.h2; omega
  have hP := Θ.fpS_par hΘ hc₀ hK hM hc j
  have ha := Θ.a_sizes hΘ hc₀ hK hc j
  have hb := Θ.b_sizes v hdn
  have hcc := Θ.cG_sizes hΘ hex hc₀ hK hM hc j
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hPκ : (pI c₀ c₁ p₀ d v u j).κ ≤ mstF (pI c₀ c₁ p₀ d v u j) := by unfold mstF; omega
  have hPq : qμ (pI c₀ c₁ p₀ d v u j) ≤ mstF (pI c₀ c₁ p₀ d v u j) := by unfold mstF; omega
  have hq : qReq (pI c₀ c₁ p₀ d v u j) = qμ (pI c₀ c₁ p₀ d v u j) * Qn n := rfl
  have hqM : qμ (pI c₀ c₁ p₀ d v u j) * Qn n ≤ Mb K₀ E₀ D₀ n j * Qn n := Nat.mul_le_mul_right _ (hPq.trans hP)
  have hr := rest_sizes (d := d) (v.expose u S) (tcC Θ d v u S) j (tyCode_le _)
  have hsz : HL.cvSz (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j) =
      (∑ i : Fin 6, Nat.size (cvA Θ c₀ c₁ p₀ d v u S j i).natAbs) + (∑ i : Fin 2, Nat.size (cvB Θ d v i).natAbs) +
      (∑ i : Fin 4, Nat.size (cvC Θ c₀ c₁ p₀ d v u S j i).natAbs) + Nat.size (qn Θ.Γ) + Nat.size (qd Θ.Γ) +
      Nat.size (tcC Θ d v u S) + Nat.size (ncV n d (v.expose u S) (tcC Θ d v u S)) + Nat.size j + 4 := rfl
  have hcs : HL.cvSz (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j) ≤ 6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1 := by
    rw [hsz]; unfold Cn; omega
  have hcr : cReqG Θ (cvG Θ c₀ c₁ p₀ d v u S j) ≤ (9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) * Θ.Wj j := by
    show (9 * HL.cvSz (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j) + 9) *
      ((HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).WA (j + 1) + (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).WA (j + 1) + HL.rndE.WA (j + 1)) ≤ _
    exact Nat.mul_le_mul (by omega) (by unfold Wj; omega)
  have hG : Mb K₀ E₀ D₀ n j + Θ.Rn n + Mb K₀ E₀ D₀ n j * Qn n +
      (9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) * Θ.Wj j + j + 6 < κ := hκ
  have hR : n * n + 3 + kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n + kap (Θ.setK.S + 4) n + fbReq n + vReq n = Θ.Rn n := rfl
  refine ⟨by omega, La_le_Lst c₀ c₁ p₀ d v u (j + 5), fun h3 => ?_, fun _ => La_le_Lst c₀ c₁ p₀ d _ 0 (j + 5),
    lt_Lst n, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  · have h1 : (cI c₀ c₁ p₀ d v u S j).κ ≤ mstF (cI c₀ c₁ p₀ d v u S j) := by unfold mstF; omega
    have h2 : mstF (cI c₀ c₁ p₀ d v u S j) ≤ Mb K₀ E₀ D₀ n j := Θ.fpS_chi hΘ hex hc₀ hK hM hc j h3
    omega
  · have : j + 6 < κ := by omega
    exact this.trans Nat.lt_two_pow_self


theorem reqF_of (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {K₀ E₀ D₀ : ℕ}
    (hM : ∀ I, HL.FixI c₀ c₁ p₀ 64 62 Θ.formC I → mstF I ≤ K₀ * (I.n + 1) ^ E₀ * (I.p + 1) ^ D₀)
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (j : ℕ) {κ : ℕ} (hκ : Θ.Gκ K₀ E₀ D₀ n j < κ) :
    ReqF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j κ (Lst n) := by
  have hdn : d ≤ n := by have := hc.h2; omega
  have hP := Θ.fpS_par hΘ hc₀ hK hM hc j
  have ha := Θ.a_sizes hΘ hc₀ hK hc j
  have hb := Θ.b_sizes v hdn
  have hcc := cF_sizes hdn v (RegNode.exposed (Θ.rule d) v h) S
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hPκ : (pI c₀ c₁ p₀ d v u j).κ ≤ mstF (pI c₀ c₁ p₀ d v u j) := by unfold mstF; omega
  have hPq : qμ (pI c₀ c₁ p₀ d v u j) ≤ mstF (pI c₀ c₁ p₀ d v u j) := by unfold mstF; omega
  have hq : qReq (pI c₀ c₁ p₀ d v u j) = qμ (pI c₀ c₁ p₀ d v u j) * Qn n := rfl
  have hqM : qμ (pI c₀ c₁ p₀ d v u j) * Qn n ≤ Mb K₀ E₀ D₀ n j * Qn n := Nat.mul_le_mul_right _ (hPq.trans hP)
  have hr := rest_sizes (d := d) (v.expose u S) (tcC Θ d v u S) j (tyCode_le _)
  have hsz : HL.cvSz (qn Θ.Γ) (qd Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j) =
      (∑ i : Fin 6, Nat.size (cvA Θ c₀ c₁ p₀ d v u S j i).natAbs) + (∑ i : Fin 2, Nat.size (cvB Θ d v i).natAbs) +
      (∑ i : Fin 4, Nat.size (cvCF d v u S i).natAbs) + Nat.size (qn Θ.Γ) + Nat.size (qd Θ.Γ) +
      Nat.size (tcC Θ d v u S) + Nat.size (ncV n d (v.expose u S) (tcC Θ d v u S)) + Nat.size j + 4 := rfl
  have hcs : HL.cvSz (qn Θ.Γ) (qd Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j) ≤ 6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1 := by
    rw [hsz]; unfold Cn; omega
  have hcr : cReqF Θ (cvF Θ c₀ c₁ p₀ d v u S j) ≤ (9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) * Θ.Wj j := by
    show (9 * HL.cvSz (qn Θ.Γ) (qd Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j) + 9) *
      ((HL.xFNE (qd Θ.Γ)).WA (j + 1) + (HL.xFDE (qn Θ.Γ)).WA (j + 1) + HL.rndE.WA (j + 1)) ≤ _
    exact Nat.mul_le_mul (by omega) (by unfold Wj; omega)
  have hG : Mb K₀ E₀ D₀ n j + Θ.Rn n + Mb K₀ E₀ D₀ n j * Qn n +
      (9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) * Θ.Wj j + j + 6 < κ := hκ
  have hR : n * n + 3 + kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n + kap (Θ.setK.S + 4) n + fbReq n + vReq n = Θ.Rn n := rfl
  refine ⟨by omega, La_le_Lst c₀ c₁ p₀ d v u (j + 5), lt_Lst n, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_⟩
  have : j + 6 < κ := by omega
  exact this.trans Nat.lt_two_pow_self


end Node

/-! ### The bounds' degrees -/

section Deg

variable (Θ : FullParams)

theorem pbn_fz : PolyBdN fz := by
  have hfb := pbn_fbBnd
  have h : PolyBdN (fun n => (4 * HL.fbBnd n + 4) * (4 * HL.fbBnd n ^ 2) + 1) := by polybd
  refine h.mono fun n => ?_
  unfold fz HL.fbBig
  exact (HL.size_pow_le' _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (HL.size_le_self _)) _)

theorem RB_Mb (K₀ E₀ D₀ : ℕ) : RB D₀ (fun n j _ => Mb K₀ E₀ D₀ n j) := by
  have h1 : PolyBdN (fun n => (n + 1) ^ E₀) := by polybd
  exact ((((RB.const K₀).mul (RB.ofN h1)).mul (RB.jpow6 D₀)).mono (by omega)).le fun _ _ _ _ => le_rfl

theorem RB_SGj : RB dK (fun n j _ => Θ.SGj n j) := by
  set C := (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).cb 1 1 + (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).cb 1 1 + (HL.xFNE (qd Θ.Γ)).cb 1 1 +
    (HL.xFDE (qn Θ.Γ)).cb 1 1 + HL.rndE.cb 1 1 with hC
  have h := (((RB.const C).mul (RB.j1.pow dK)).mul (RB.ofN pbn_Lst)).mono (D' := dK) (by omega)
  refine h.le fun n j c _ => ?_
  have hL1 := one_le_Lst n
  have hj : 1 ≤ j + 1 := by omega
  have e1 := HL.Ex.cb_le_pow hj hL1 (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)) (D := dK) (by rw [dk_xGNE]; unfold dK; omega)
  have e2 := HL.Ex.cb_le_pow hj hL1 (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)) (D := dK) (by rw [dk_xGDE]; unfold dK; omega)
  have e3 := HL.Ex.cb_le_pow hj hL1 (HL.xFNE (qd Θ.Γ)) (D := dK) (by rw [dk_xFNE]; unfold dK; omega)
  have e4 := HL.Ex.cb_le_pow hj hL1 (HL.xFDE (qn Θ.Γ)) (D := dK) (by rw [dk_xFDE]; unfold dK; omega)
  have e5 := HL.Ex.cb_le_pow hj hL1 HL.rndE (D := dK) (by unfold dK; omega)
  calc Θ.SGj n j ≤ (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).cb 1 1 * (j + 1) ^ dK * Lst n +
        (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).cb 1 1 * (j + 1) ^ dK * Lst n + (HL.xFNE (qd Θ.Γ)).cb 1 1 * (j + 1) ^ dK * Lst n +
        (HL.xFDE (qn Θ.Γ)).cb 1 1 * (j + 1) ^ dK * Lst n + HL.rndE.cb 1 1 * (j + 1) ^ dK * Lst n := by
          unfold SGj; omega
    _ = C * (j + 1) ^ dK * Lst n := by rw [hC]; ring

theorem pbn_SGn : PolyBdN Θ.SGn := by
  have hL := pbn_Lst
  have hfb := pbn_fbBnd
  unfold SGn HL.vlS HL.fbCS HL.qblS HL.kS HL.setSB HL.parseS
  polybd'

theorem RB_Wj : RB dW (fun _ j _ => Θ.Wj j) := by
  set C := (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).WA 1 + (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).WA 1 + (HL.xFNE (qd Θ.Γ)).WA 1 +
    (HL.xFDE (qn Θ.Γ)).WA 1 + HL.rndE.WA 1 with hC
  have h := ((RB.const C).mul (RB.j1.pow dW)).mono (D' := dW) (by omega)
  refine h.le fun n j c _ => ?_
  have hj : 1 ≤ j + 1 := by omega
  have e1 := HL.Ex.WA_le_pow hj (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)) (D := dW) (by rw [dgA_xGNE]; unfold dW; omega)
  have e2 := HL.Ex.WA_le_pow hj (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)) (D := dW) (by rw [dgA_xGDE]; unfold dW; omega)
  have e3 := HL.Ex.WA_le_pow hj (HL.xFNE (qd Θ.Γ)) (D := dW) (by rw [dgA_xFNE]; unfold dW; omega)
  have e4 := HL.Ex.WA_le_pow hj (HL.xFDE (qn Θ.Γ)) (D := dW) (by rw [dgA_xFDE]; unfold dW; omega)
  have e5 := HL.Ex.WA_le_pow hj HL.rndE (D := dW) (by unfold dW; omega)
  calc Θ.Wj j ≤ (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).WA 1 * (j + 1) ^ dW + (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).WA 1 * (j + 1) ^ dW +
        (HL.xFNE (qd Θ.Γ)).WA 1 * (j + 1) ^ dW + (HL.xFDE (qn Θ.Γ)).WA 1 * (j + 1) ^ dW +
        HL.rndE.WA 1 * (j + 1) ^ dW := by unfold Wj; omega
    _ = C * (j + 1) ^ dW := by rw [hC]; ring

theorem pbn_Rn : PolyBdN Θ.Rn := by
  have h1 : PolyBdN (fun n => n + 1) := by polybd
  have h1' : ∀ n, 1 ≤ n + 1 := fun n => by omega
  have hk1 := pbn_WA (HL.kNE (qn Θ.cp) (qd Θ.cp) Θ.m₁) h1 h1'
  have hk2 := pbn_WA (HL.kDE (qn Θ.cp) (qd Θ.cp) Θ.m₁) h1 h1'
  have hv1 := pbn_WA HL.vldE h1 h1'
  have hv2 := pbn_WA HL.zeroE h1 h1'
  have hfb1 : ∀ n, 1 ≤ HL.fbBnd n := fun n => by unfold HL.fbBnd; omega
  have hfs := pbn_sumWA pbn_fbBnd hfb1 HL.fbEs
  have hfz : PolyBdN (fun n => Nat.size (HL.fbBig n)) := pbn_fz
  unfold Rn kReq kap fbReq vReq
  polybd

theorem pbn_Qn : PolyBdN Qn := by
  have h1 : PolyBdN (fun n => n + 1) := by polybd
  have h1' : ∀ n, 1 ≤ n + 1 := fun n => by omega
  have a1 := pbn_WA HL.kQE h1 h1'
  have a2 := pbn_WA HL.pQE h1 h1'
  have a3 := pbn_WA HL.eQE h1 h1'
  have a4 := pbn_WA HL.cQE h1 h1'
  have a5 := pbn_WA HL.nQE h1 h1'
  have a6 := pbn_WA HL.dQE h1 h1'
  unfold Qn
  polybd

theorem pbn_Cn : PolyBdN Θ.Cn := by
  have hk : PolyBdN Θ.kz := by
    have h : PolyBdN (fun n => n * ((qn Θ.cp + qd Θ.cp + 1) ^ 2 * (n + 1) ^ 8) + 1) := by polybd
    refine h.mono fun n => ?_
    unfold kz
    exact (HL.size_pow_le' _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (HL.size_le_self _)) _)
  have hb : PolyBdN Θ.bz := by
    have h : PolyBdN (fun n => Θ.setK.bn + (2 * (Θ.setK.cen * n * n + 1) + 1) + Θ.setK.bd) := by polybd
    refine h.mono fun n => ?_
    unfold bz
    have e1 := HL.size_mul_le' Θ.setK.bn (3 ^ (Θ.setK.cen * n * n + 1))
    have e2 := HL.size_pow_le' 3 (Θ.setK.cen * n * n + 1)
    have e3 : Nat.size 3 = 2 := by decide
    have e4 := HL.size_le_self Θ.setK.bn
    have e5 := HL.size_le_self Θ.setK.bd
    rw [e3] at e2
    omega
  have hf := pbn_fz
  unfold Cn
  polybd

theorem RB_Gκ (K₀ E₀ D₀ : ℕ) : RB (D₀ + 1 + dW) (fun n j _ => Θ.Gκ K₀ E₀ D₀ n j + 1) := by
  have hM := RB_Mb K₀ E₀ D₀
  have hR := RB.ofN Θ.pbn_Rn
  have hQ := RB.ofN pbn_Qn
  have hC := RB.ofN Θ.pbn_Cn
  have hW := Θ.RB_Wj
  have h6 : RB (D₀ + 1) (fun n j c => 6 * Mb K₀ E₀ D₀ n j) := ((RB.const 6).mul hM).mono (by omega)
  have hC' : RB (D₀ + 1) (fun n j c => Θ.Cn n) := hC.mono (by omega)
  have hj' : RB (D₀ + 1) (fun n j c => j + 1) := RB.j1.mono (by omega)
  have h9 : RB (D₀ + 1) (fun n j c => 9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + (j + 1))) :=
    ((RB.const 9).mul ((h6.add hC').add hj')).mono (by omega)
  have h1 : RB (D₀ + 1) (fun n j c => 9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) :=
    (h9.add ((RB.const 9).mono (by omega))).le fun _ _ _ _ => by omega
  have t1 : RB (D₀ + 1 + dW) (fun n j c => Mb K₀ E₀ D₀ n j) := hM.mono (by omega)
  have t2 : RB (D₀ + 1 + dW) (fun n j c => Θ.Rn n) := hR.mono (by omega)
  have t3 : RB (D₀ + 1 + dW) (fun n j c => Mb K₀ E₀ D₀ n j * Qn n) := (hM.mul hQ).mono (by omega)
  have t4 : RB (D₀ + 1 + dW) (fun n j c => (9 * (6 * Mb K₀ E₀ D₀ n j + Θ.Cn n + j + 1) + 9) * Θ.Wj j) := h1.mul hW
  have t5 : RB (D₀ + 1 + dW) (fun n j c => j + 1) := RB.j1.mono (by omega)
  have t6 : RB (D₀ + 1 + dW) (fun n j c => 6) := (RB.const 6).mono (by omega)
  have h := ((((t1.add t2).add t3).add t4).add t5).add t6
  refine h.le fun n j c _ => ?_
  unfold Gκ
  omega

end Deg

end

end FullParams

end RegularSampling
