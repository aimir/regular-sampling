/-
  Certified numerics on the machine: the syntactic factors `W K`, `WA K` of an expression are polynomials in the fold
  bound `K`: `W K ≤ W 1 · K^{dg}` and `WA K ≤ WA 1 · K^{dgA}` for `K ≥ 1` (`W_le`, `WA_le`).
-/
import RegularSampling.Machine.RM.HLExB

namespace RegularSampling

namespace RM

namespace HL

variable {a b : ℕ}

namespace Ex

/-- The degree of `W` in `K`. -/
def dg : Ex a b → ℕ
  | .c _ => 0
  | .v _ => 0
  | .l _ => 0
  | .get _ _ => 0
  | .op _ e₁ e₂ => max e₁.dg e₂.dg
  | .ite _ e₁ e₂ => max e₁.dg e₂.dg
  | .fold _ _ _ e => e.dg + 1
  | .iter _ _ _ => 0
  | .lett e₁ e₂ => e₁.dg + e₂.dg

/-- The degree of `WA` in `K`. -/
def dgA : Ex a b → ℕ
  | .c _ => 0
  | .v _ => 0
  | .l _ => 0
  | .get _ i => i.dgA
  | .op _ e₁ e₂ => max (max e₁.dg e₂.dg) (max e₁.dgA e₂.dgA)
  | .ite d e₁ e₂ => max d.dgA (max e₁.dgA e₂.dgA)
  | .fold _ _ n e => max (e.dg + 1) (max n.dgA e.dgA)
  | .iter _ _ _ => 0
  | .lett e₁ e₂ => max e₁.dgA (e₁.dg + e₂.dgA)

theorem pow_le_pow_of_le {K : ℕ} (hK : 1 ≤ K) {d D : ℕ} (h : d ≤ D) : K ^ d ≤ K ^ D := Nat.pow_le_pow_right hK h

theorem W_le {K : ℕ} (hK : 1 ≤ K) : ∀ e : Ex a b, e.W K ≤ e.W 1 * K ^ e.dg
  | .c _ | .v _ | .l _ | .get _ _ | .iter _ _ _ => by simp [W, dg]
  | .op _ e₁ e₂ => by
    have h1 := W_le hK e₁
    have h2 := W_le hK e₂
    have p1 := Nat.mul_le_mul_left (e₁.W 1) (pow_le_pow_of_le hK (le_max_left e₁.dg e₂.dg))
    have p2 := Nat.mul_le_mul_left (e₂.W 1) (pow_le_pow_of_le hK (le_max_right e₁.dg e₂.dg))
    have p3 : 1 ≤ K ^ max e₁.dg e₂.dg := Nat.one_le_pow _ _ hK
    simp only [W, dg]
    nlinarith
  | .ite _ e₁ e₂ => by
    have h1 := W_le hK e₁
    have h2 := W_le hK e₂
    have p1 := Nat.mul_le_mul_left (e₁.W 1) (pow_le_pow_of_le hK (le_max_left e₁.dg e₂.dg))
    have p2 := Nat.mul_le_mul_left (e₂.W 1) (pow_le_pow_of_le hK (le_max_right e₁.dg e₂.dg))
    simp only [W, dg]
    nlinarith
  | .fold _ _ _ e => by
    have h := W_le hK e
    have p1 : 1 ≤ K ^ (e.dg + 1) := Nat.one_le_pow _ _ hK
    have p2 : K ≤ K ^ (e.dg + 1) := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ (e.dg + 1) := pow_le_pow_of_le hK (by omega)
    have p3 : K * (e.W 1 * K ^ e.dg) = e.W 1 * K ^ (e.dg + 1) := by rw [pow_succ]; ring
    have p4 := Nat.mul_le_mul_left K h
    simp only [W, dg]
    nlinarith
  | .lett e₁ e₂ => by
    have h1 := W_le hK e₁
    have h2 := W_le hK e₂
    simp only [W, dg]
    calc e₁.W K * e₂.W K ≤ (e₁.W 1 * K ^ e₁.dg) * (e₂.W 1 * K ^ e₂.dg) := Nat.mul_le_mul h1 h2
      _ = e₁.W 1 * e₂.W 1 * K ^ (e₁.dg + e₂.dg) := by rw [pow_add]; ring

theorem WA_le {K : ℕ} (hK : 1 ≤ K) : ∀ e : Ex a b, e.WA K ≤ e.WA 1 * K ^ e.dgA
  | .c _ | .v _ | .l _ | .iter _ _ _ => by simp [WA, dgA]
  | .get _ i => by
    have h := WA_le hK i
    have p : 1 ≤ K ^ i.dgA := Nat.one_le_pow _ _ hK
    simp only [WA, dgA]
    nlinarith
  | .op _ e₁ e₂ => by
    have h1 := W_le hK e₁
    have h2 := W_le hK e₂
    have h3 := WA_le hK e₁
    have h4 := WA_le hK e₂
    set D := max (max e₁.dg e₂.dg) (max e₁.dgA e₂.dgA)
    have q1 := Nat.mul_le_mul_left (e₁.W 1) (pow_le_pow_of_le hK (show e₁.dg ≤ D by omega))
    have q2 := Nat.mul_le_mul_left (e₂.W 1) (pow_le_pow_of_le hK (show e₂.dg ≤ D by omega))
    have q3 := Nat.mul_le_mul_left (e₁.WA 1) (pow_le_pow_of_le hK (show e₁.dgA ≤ D by omega))
    have q4 := Nat.mul_le_mul_left (e₂.WA 1) (pow_le_pow_of_le hK (show e₂.dgA ≤ D by omega))
    have p : 1 ≤ K ^ D := Nat.one_le_pow _ _ hK
    simp only [WA, dgA]
    nlinarith
  | .ite d e₁ e₂ => by
    have h0 := WA_le hK d
    have h3 := WA_le hK e₁
    have h4 := WA_le hK e₂
    set D := max d.dgA (max e₁.dgA e₂.dgA)
    have q0 := Nat.mul_le_mul_left (d.WA 1) (pow_le_pow_of_le hK (show d.dgA ≤ D by omega))
    have q3 := Nat.mul_le_mul_left (e₁.WA 1) (pow_le_pow_of_le hK (show e₁.dgA ≤ D by omega))
    have q4 := Nat.mul_le_mul_left (e₂.WA 1) (pow_le_pow_of_le hK (show e₂.dgA ≤ D by omega))
    simp only [WA, dgA]
    nlinarith
  | .fold _ _ n e => by
    have h1 := W_le hK e
    have h2 := WA_le hK n
    have h3 := WA_le hK e
    set D := max (e.dg + 1) (max n.dgA e.dgA)
    have p1 : 1 ≤ K ^ D := Nat.one_le_pow _ _ hK
    have p2 : K ≤ K ^ D := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ D := pow_le_pow_of_le hK (by omega)
    have p3 : K * (e.W 1 * K ^ e.dg) ≤ e.W 1 * K ^ D := by
      calc K * (e.W 1 * K ^ e.dg) = e.W 1 * K ^ (e.dg + 1) := by rw [pow_succ]; ring
        _ ≤ e.W 1 * K ^ D := Nat.mul_le_mul_left _ (pow_le_pow_of_le hK (by omega))
    have p4 := Nat.mul_le_mul_left K h1
    have q2 := Nat.mul_le_mul_left (n.WA 1) (pow_le_pow_of_le hK (show n.dgA ≤ D by omega))
    have q3 := Nat.mul_le_mul_left (e.WA 1) (pow_le_pow_of_le hK (show e.dgA ≤ D by omega))
    simp only [WA, W, dgA]
    nlinarith
  | .lett e₁ e₂ => by
    have h1 := W_le hK e₁
    have h3 := WA_le hK e₁
    have h4 := WA_le hK e₂
    set D := max e₁.dgA (e₁.dg + e₂.dgA)
    have q3 := Nat.mul_le_mul_left (e₁.WA 1) (pow_le_pow_of_le hK (show e₁.dgA ≤ D by omega))
    have q5 : e₁.W K * e₂.WA K ≤ e₁.W 1 * e₂.WA 1 * K ^ D := by
      calc e₁.W K * e₂.WA K ≤ (e₁.W 1 * K ^ e₁.dg) * (e₂.WA 1 * K ^ e₂.dgA) := Nat.mul_le_mul h1 h4
        _ = e₁.W 1 * e₂.WA 1 * K ^ (e₁.dg + e₂.dgA) := by rw [pow_add]; ring
        _ ≤ e₁.W 1 * e₂.WA 1 * K ^ D := Nat.mul_le_mul_left _ (pow_le_pow_of_le hK (by omega))
    simp only [WA, dgA]
    nlinarith

/-- A uniform bound: `WA K ≤ WA 1 · K^D` for any `D ≥ dgA`. -/
theorem WA_le_pow {K : ℕ} (hK : 1 ≤ K) (e : Ex a b) {D : ℕ} (hD : e.dgA ≤ D) : e.WA K ≤ e.WA 1 * K ^ D :=
  (WA_le hK e).trans (Nat.mul_le_mul_left _ (pow_le_pow_of_le hK hD))

theorem W_le_pow {K : ℕ} (hK : 1 ≤ K) (e : Ex a b) {D : ℕ} (hD : e.dg ≤ D) : e.W K ≤ e.W 1 * K ^ D :=
  (W_le hK e).trans (Nat.mul_le_mul_left _ (pow_le_pow_of_le hK hD))


/-- The degree of the operation count `cb K L` in `K`. -/
def dk : Ex a b → ℕ
  | .c _ => 0
  | .v _ => 0
  | .l _ => 0
  | .get _ i => i.dk
  | .op _ e₁ e₂ => max e₁.dk e₂.dk
  | .ite d e₁ e₂ => max d.dk (max e₁.dk e₂.dk)
  | .fold _ _ n e => max n.dk (e.dk + 1)
  | .iter c₀ n e => max (max c₀.dk n.dk) (e.dk + 1)
  | .lett e₁ e₂ => max e₁.dk e₂.dk

/-- **The operation count is polynomial**: `cb K L ≤ cb 1 1 · K^{dk} · L` for `K, L ≥ 1`. -/
theorem cb_le {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) : ∀ e : Ex a b, e.cb K L ≤ e.cb 1 1 * K ^ e.dk * L
  | .c _ | .v _ | .l _ => by simp only [cb, dk, pow_zero, mul_one]; omega
  | .get _ i => by
    have h := cb_le hK hL i
    have p : 1 ≤ K ^ i.dk := Nat.one_le_pow _ _ hK
    have p2 : L ≤ K ^ i.dk * L := Nat.le_mul_of_pos_left _ (by omega)
    simp only [cb, dk]
    nlinarith
  | .op _ e₁ e₂ => by
    have h1 := cb_le hK hL e₁
    have h2 := cb_le hK hL e₂
    set D := max e₁.dk e₂.dk
    have q1 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (e₁.cb 1 1) (pow_le_pow_of_le hK (show e₁.dk ≤ D by omega)))
    have q2 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (e₂.cb 1 1) (pow_le_pow_of_le hK (show e₂.dk ≤ D by omega)))
    have p : 1 ≤ K ^ D * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    simp only [cb, dk]
    nlinarith
  | .ite d e₁ e₂ => by
    have h0 := cb_le hK hL d
    have h1 := cb_le hK hL e₁
    have h2 := cb_le hK hL e₂
    set D := max d.dk (max e₁.dk e₂.dk)
    have q0 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (d.cb 1 1) (pow_le_pow_of_le hK (show d.dk ≤ D by omega)))
    have q1 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (e₁.cb 1 1) (pow_le_pow_of_le hK (show e₁.dk ≤ D by omega)))
    have q2 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (e₂.cb 1 1) (pow_le_pow_of_le hK (show e₂.dk ≤ D by omega)))
    have p : 1 ≤ K ^ D * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    have m1 : e₁.cb 1 1 * K ^ D * L ≤ max (e₁.cb 1 1) (e₂.cb 1 1) * K ^ D * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
    have m2 : e₂.cb 1 1 * K ^ D * L ≤ max (e₁.cb 1 1) (e₂.cb 1 1) * K ^ D * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
    have hm : max (e₁.cb K L) (e₂.cb K L) ≤ max (e₁.cb 1 1) (e₂.cb 1 1) * K ^ D * L :=
      max_le (by nlinarith) (by nlinarith)
    simp only [cb, dk]
    nlinarith
  | .fold _ _ n e => by
    have h0 := cb_le hK hL n
    have h1 := cb_le hK hL e
    set D := max n.dk (e.dk + 1)
    have q0 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (n.cb 1 1) (pow_le_pow_of_le hK (show n.dk ≤ D by omega)))
    have p : 1 ≤ K ^ D * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    have pK : K * L ≤ K ^ D * L := Nat.mul_le_mul_right _ (by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ D := pow_le_pow_of_le hK (by omega))
    have p3 : K * (e.cb 1 1 * K ^ e.dk * L) ≤ e.cb 1 1 * K ^ D * L := by
      calc K * (e.cb 1 1 * K ^ e.dk * L) = e.cb 1 1 * K ^ (e.dk + 1) * L := by rw [pow_succ]; ring
        _ ≤ e.cb 1 1 * K ^ D * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow_of_le hK (by omega)))
    have p4 := Nat.mul_le_mul_left K h1
    simp only [cb, dk]
    nlinarith
  | .iter c₀ n e => by
    have hc := cb_le hK hL c₀
    have h0 := cb_le hK hL n
    have h1 := cb_le hK hL e
    set D := max (max c₀.dk n.dk) (e.dk + 1)
    have qc := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (c₀.cb 1 1) (pow_le_pow_of_le hK (show c₀.dk ≤ D by omega)))
    have q0 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (n.cb 1 1) (pow_le_pow_of_le hK (show n.dk ≤ D by omega)))
    have p : 1 ≤ K ^ D * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    have pK : K * L ≤ K ^ D * L := Nat.mul_le_mul_right _ (by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ D := pow_le_pow_of_le hK (by omega))
    have p3 : K * (e.cb 1 1 * K ^ e.dk * L) ≤ e.cb 1 1 * K ^ D * L := by
      calc K * (e.cb 1 1 * K ^ e.dk * L) = e.cb 1 1 * K ^ (e.dk + 1) * L := by rw [pow_succ]; ring
        _ ≤ e.cb 1 1 * K ^ D * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow_of_le hK (by omega)))
    have p4 := Nat.mul_le_mul_left K h1
    simp only [cb, dk]
    nlinarith
  | .lett e₁ e₂ => by
    have h1 := cb_le hK hL e₁
    have h2 := cb_le hK hL e₂
    set D := max e₁.dk e₂.dk
    have q1 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (e₁.cb 1 1) (pow_le_pow_of_le hK (show e₁.dk ≤ D by omega)))
    have q2 := Nat.mul_le_mul_right L (Nat.mul_le_mul_left (e₂.cb 1 1) (pow_le_pow_of_le hK (show e₂.dk ≤ D by omega)))
    have p : 1 ≤ K ^ D * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    simp only [cb, dk]
    nlinarith

theorem cb_le_pow {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (e : Ex a b) {D : ℕ} (hD : e.dk ≤ D) :
    e.cb K L ≤ e.cb 1 1 * K ^ D * L :=
  (cb_le hK hL e).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow_of_le hK hD)))

end Ex

end HL

end RM

end RegularSampling
