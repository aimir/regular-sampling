/-
  The bias programs' runs at a node.

  `sG = coinL cls Kx (coinPG …)` and `sF = coinL cls Kx (coinPF …)`: the LOOP prefix (classification of the parent
  and the child, the child's count), the HL coin program at the offset `κ = Kx(n, j)` and the array bound
  `Lst n` (`La` with `m` replaced by `n`), and the cleanup. `runG` / `runF` give the runs from the node's
  requirements on `κ` (`ReqG` / `ReqF`).
-/
import RegularSampling.Full.CoinMath

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num

noncomputable section

/-- The array bound of an input: `La` with `m` replaced by `n`. -/
def LfI (I : HL.FpIn) : ℕ :=
  I.n + 1 + I.n * I.n + I.r₀ * I.ℓ₀ * (I.r₀ * I.ℓ₀) + HL.twoPow (I.r₀ * I.ℓ₀) + I.ℓ₀ * (I.ℓ₀ + 3) +
    I.r₀ * I.ℓ₀ + I.r₀ + 2

theorem La_le_LfI (I : HL.FpIn) : I.La ≤ LfI I := by
  have hm : I.m ≤ I.n := HL.resL_len_le _ _
  have := Nat.mul_le_mul hm hm
  unfold HL.FpIn.La LfI
  generalize HL.twoPow (I.r₀ * I.ℓ₀) = T
  omega

/-- The array bound at `n` (`ℓ₀ = 64`, `r₀ = 62`). -/
def Lst (n : ℕ) : ℕ := LfI ⟨0, 0, 0, n, 0, 0, 0, 0, 0, 64, 62⟩

theorem LfI_node (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (w' : RegNode n) (u p : ℕ) :
    LfI (nodeI c₀ c₁ p₀ d w' u p) = Lst n := rfl

theorem La_le_Lst (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (w' : RegNode n) (u p : ℕ) :
    (nodeI c₀ c₁ p₀ d w' u p).La ≤ Lst n :=
  (La_le_LfI _).trans (LfI_node c₀ c₁ p₀ d w' u p).le

theorem lt_Lst (n : ℕ) : n < Lst n := by unfold Lst LfI; dsimp only; omega

section Run

variable (X w : ℕ) (hw : 310 + w ≤ X) (Θ : FullParams) (c₀ c₁ p₀ : ℕ)

/-- **The generic coin's requirements** on the offset `κ` and the array bound `L` at a node. -/
structure ReqG {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (j κ L : ℕ) : Prop where
  hκF : (pI c₀ c₁ p₀ d v u j).κ ≤ κ
  hLF : (pI c₀ c₁ p₀ d v u j).La ≤ L
  hκF' : 3 < tcC Θ d v u S → (cI c₀ c₁ p₀ d v u S j).κ ≤ κ
  hLF' : 3 < tcC Θ d v u S → (cI c₀ c₁ p₀ d v u S j).La ≤ L
  hnL : n < L
  hκn : n * n + 3 ≤ κ
  hκq : qReq (pI c₀ c₁ p₀ d v u j) < κ
  hκk : kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n < κ
  hκs : kap (Θ.setK.S + 4) n ≤ κ
  hκf : fbReq n < κ
  hκv : vReq n < κ
  hκc : cReqG Θ (cvG Θ c₀ c₁ p₀ d v u S j) < κ
  hκj : j + 6 < 2 ^ κ

/-- **The FB coin's requirements.** -/
structure ReqF {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (j κ L : ℕ) : Prop where
  hκF : (pI c₀ c₁ p₀ d v u j).κ ≤ κ
  hLF : (pI c₀ c₁ p₀ d v u j).La ≤ L
  hnL : n < L
  hκn : n * n + 3 ≤ κ
  hκq : qReq (pI c₀ c₁ p₀ d v u j) < κ
  hκk : kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n < κ
  hκs : kap (Θ.setK.S + 4) n ≤ κ
  hκf : fbReq n < κ
  hκc : cReqF Θ (cvF Θ c₀ c₁ p₀ d v u S j) < κ
  hκj : j + 6 < 2 ^ κ

/-- The prefix's and cleanup's operation count. -/
def preSteps (Sp : Polynomial ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) : ℕ :=
  (18 + Sp.eval n + 3 + (3 * (14 + (w + 1)) + 1)) + ((chS n + Sp.eval n + 9) +
    ((4 + 4 + cntS n (encE (v.expose u S).E) (tyCode (Θ.nodeType d (v.expose u S)))) + (3 * (14 + (w + 1)) + 1)))

theorem Kx_at {Kx : RM.LE (7 + abC X)} {κf : ℕ → ℕ → ℕ}
    (hKx : ∀ τ : Fin (7 + abC X) → ℕ, Kx.eval τ = κf (τ (pRC X 0)) (τ (vA (abC X) 0)))
    {n d : ℕ} (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (z : Fin (2 + X) → ℕ) (j u' : ℕ) :
    Kx.eval (Function.update (pSt X w hw Θ d v u S
      (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u'))) (rTH X w hw) 1) = κf n j := by
  rw [hKx]
  have h1 := rTH_val X w hw
  have h2 := pRC_val X 0
  rw [Function.update_of_ne (ne_of_val' (by omega)),
    Function.update_of_ne (ne_of_val' (by simp [vA]; omega)), pSt_pRC, pSt_vA0]
  rfl

/-- **The generic coin's run at a node.** -/
theorem runG (hΘ : Θ.Supported) (hex : Θ.ExactAll) (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m))
    (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ) (hcls : ClsSpec w Θ cls Sp Bp)
    (Kx : RM.LE (7 + abC X)) (κf : ℕ → ℕ → ℕ)
    (hKx : ∀ τ : Fin (7 + abC X) → ℕ, Kx.eval τ = κf (τ (pRC X 0)) (τ (vA (abC X) 0)))
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (z : Fin (2 + X) → ℕ) (hz : ∀ x : Fin X, 2 ≤ x.val → z (zS X x) = 0) (j u' : ℕ) (hu' : u' < 2 ^ j) {W : ℕ}
    (hm0 : max (j + 1) (msz (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)) ≤ W)
    (hBW : Bp.eval n ≤ W) (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W)
    (hVW : tyCode (Θ.nodeType d (cChild Θ d v h S)) < 2 →
      Nat.size (VB n (setM (encE (cChild Θ d v h S).E) n)) ≤ W)
    (hR : ReqG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j (κf n j) (Lst n)) :
    LS.Run (coinL X w hw cls Kx (coinPG Θ c₀ c₁ p₀))
      (apE (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z) (j, u'))
      (apA (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)
        (fun j => (cvG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res) j u')
      (preSteps w Θ Sp d v (RegNode.exposed (Θ.rule d) v h) S +
        ((Kx.steps + 12 * κf n j + stG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j (Lst n) +
          9 * (160 + 24 + 5) + 40) + (3 * 5 + 1)))
      (max W (Nat.size (HL.VB (2 ^ κf n j) (Lst n)))) := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hdn : d ≤ n := by have := hc.h2; omega
  have hP := Θ.coinG_node hΘ hex hc₀ hK hc j hR.hκF hR.hLF hR.hκF' hR.hLF' hR.hnL hR.hκn hR.hκq hR.hκk hR.hκs
    hR.hκf hR.hκv hR.hκc hR.hκj
  have hj : j < 2 ^ κf n j := by have := hR.hκj; omega
  obtain ⟨hF, hZ, hg⟩ := coin_init X w hw Θ c₀ c₁ p₀ v u S z j u' (cvC Θ c₀ c₁ p₀ d v u S j)
    (HL.aJ j (HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0))
      (HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0)))
    (L := Lst n) hR.hκn hj hdn
  have r := coinL_apx X w hw Θ cls Sp Bp hcls hc.h2 v u S z hz j u' hu' hm0 hBW hW1 hW2 hVW Kx
    (coinPG Θ c₀ c₁ p₀) (Kx_at X w hw Θ hKx v u S z j u') rfl hP hg ⟨hF, hZ⟩
    (fun j => (cvG Θ c₀ c₁ p₀ d v u S j).res) (fun τ' h => h)
  exact r

/-- **The FB coin's run at a node.** -/
theorem runF (hΘ : Θ.Supported) (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m))
    (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ) (hcls : ClsSpec w Θ cls Sp Bp)
    (Kx : RM.LE (7 + abC X)) (κf : ℕ → ℕ → ℕ)
    (hKx : ∀ τ : Fin (7 + abC X) → ℕ, Kx.eval τ = κf (τ (pRC X 0)) (τ (vA (abC X) 0)))
    {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (z : Fin (2 + X) → ℕ) (hz : ∀ x : Fin X, 2 ≤ x.val → z (zS X x) = 0) (j u' : ℕ) (hu' : u' < 2 ^ j) {W : ℕ}
    (hm0 : max (j + 1) (msz (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)) ≤ W)
    (hBW : Bp.eval n ≤ W) (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W)
    (hVW : tyCode (Θ.nodeType d (cChild Θ d v h S)) < 2 →
      Nat.size (VB n (setM (encE (cChild Θ d v h S).E) n)) ≤ W)
    (hR : ReqF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j (κf n j) (Lst n)) :
    LS.Run (coinL X w hw cls Kx (coinPF Θ c₀ c₁ p₀))
      (apE (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z) (j, u'))
      (apA (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)
        (fun j => (cvF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res) j u')
      (preSteps w Θ Sp d v (RegNode.exposed (Θ.rule d) v h) S +
        ((Kx.steps + 12 * κf n j + stF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j (Lst n) +
          9 * (160 + 24 + 5) + 40) + (3 * 5 + 1)))
      (max W (Nat.size (HL.VB (2 ^ κf n j) (Lst n)))) := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hdn : d ≤ n := by have := hc.h2; omega
  have hP := Θ.coinF_node hΘ hc₀ hK hc j hR.hκF hR.hLF hR.hnL hR.hκn hR.hκq hR.hκk hR.hκs hR.hκf hR.hκc hR.hκj
  have hj : j < 2 ^ κf n j := by have := hR.hκj; omega
  obtain ⟨hF, hZ, hg⟩ := coin_init X w hw Θ c₀ c₁ p₀ v u S z j u' (cvCF d v u S)
    (HL.aJ j (HL.xFN (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvCF d v u S) 0))
      (HL.xFD (qn Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvCF d v u S) 0)))
    (L := Lst n) hR.hκn hj hdn
  have r := coinL_apx X w hw Θ cls Sp Bp hcls hc.h2 v u S z hz j u' hu' hm0 hBW hW1 hW2 hVW Kx
    (coinPF Θ c₀ c₁ p₀) (Kx_at X w hw Θ hKx v u S z j u') rfl hP hg ⟨hF, hZ⟩
    (fun j => (cvF Θ c₀ c₁ p₀ d v u S j).res) (fun τ' h => h)
  exact r

end Run

end

end FullParams

end RegularSampling
