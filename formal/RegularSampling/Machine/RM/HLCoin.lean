/-
  Certified numerics on the machine: the conditional-Bernoulli coin value of a node, as one HL program.

  `cbProg c₀ = parseP; parP c₀; betaC; cbVal` (layout of `HLCB`): read the node (`n, d, E, A`, exposed vertex `u`),
  compute the β* parameters for precision `j`, run the β* iteration, and evaluate the coin value
  `cbA (wX Q N u) a rest k j` for the candidate at position `t` and `k` remaining choices. `cbProg_HT` is its triple.
-/
import RegularSampling.Machine.RM.HLParams

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

/-! ### Triples under renaming and framing -/

section Rename

variable {a b a' b' : ℕ} {f : Fin a → Fin a'} {g : Fin b → Fin b'} {O L : ℕ}

theorem good_pull (τ : St a' b') (hg : Good O L τ) : Good O L (pull f g τ) :=
  ⟨fun x => hg.1 (f x), fun A t => hg.2.1 (g A) t, fun A t ht => hg.2.2 (g A) t ht⟩

/-- **Triples of renamed programs**, with a frame `R` on the registers outside the image. -/
theorem HT.rename (hf : Function.Injective f) (hg : Function.Injective g) {P Q : St a b → Prop} {s : HS a b}
    {S : ℕ} (h : HT O L P s Q S) {R : St a' b' → Prop} (hR : ∀ τ σ, R τ → R (push f g τ σ)) :
    HT O L (fun τ => P (pull f g τ) ∧ R τ) (s.rename f g) (fun τ' => Q (pull f g τ') ∧ R τ') S := by
  intro τ hgτ hp
  obtain ⟨a1, b1, c1⟩ := h (pull f g τ) (good_pull τ hgτ) hp.1
  refine ⟨(safe_rename hf hg s τ).2 a1, ?_, ?_⟩
  · rw [exec_rename hf hg]; show Q _ ∧ R _; rw [pull_push hf hg]; exact ⟨b1, hR τ _ hp.2⟩
  · rw [steps_rename hf hg]; exact c1

theorem push_s_out (τ : St a' b') (σ : St a b) {x : Fin a'} (hx : ∀ y, f y ≠ x) : (push f g τ σ).s x = τ.s x :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx y hy

theorem push_A_out (τ : St a' b') (σ : St a b) {B : Fin b'} (hB : ∀ y, g y ≠ B) : (push f g τ σ).A B = τ.A B :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hB y hy

end Rename

/-- **Framing.** -/
theorem HT.frame {a b O L : ℕ} {P Q R : St a b → Prop} {s : HS a b} {S : ℕ} (h : HT O L P s Q S)
    (hR : ∀ σ, R σ → R (s.exec σ)) : HT O L (fun σ => P σ ∧ R σ) s (fun σ => Q σ ∧ R σ) S := fun σ hg hp => by
  obtain ⟨a1, b1, c1⟩ := h σ hg hp.1
  exact ⟨a1, ⟨b1, hR σ hp.2⟩, c1⟩

/-! ### The β* program in the coin layout -/

def fB : Fin 24 → Fin 40 := Fin.castLE (by norm_num)
def gB : Fin 3 → Fin 6 := Fin.castLE (by norm_num)

theorem fB_inj : Function.Injective fB := Fin.castLE_injective _
theorem gB_inj : Function.Injective gB := Fin.castLE_injective _

/-- `betaP` on the first 24 variables and 3 arrays. -/
def betaC : HS 40 6 := betaP.rename fB gB

theorem fB_out (x : Fin 40) (hx : 24 ≤ x.val) : ∀ y, fB y ≠ x := fun y hy => by
  have := congrArg Fin.val hy; simp [fB] at this; omega

theorem gB_out (B : Fin 6) (hB : 3 ≤ B.val) : ∀ y, gB y ≠ B := fun y hy => by
  have := congrArg Fin.val hy; simp [gB] at this; omega

/-! ### The program -/

/-- **The conditional-Bernoulli coin value of a node.** -/
def cbProg (c₀ : ℕ) : HS 40 6 := .seq parseP (.seq (parP c₀) (.seq betaC cbVal))

/-- The number of residual vertices. -/
def mOf (E n : ℕ) : ℕ := (resL E n).length

/-- The residual degrees, by position. -/
def yOf (n d E A : ℕ) : Fin (mOf E n) → ℕ := fun q => rdY n d E A (resR E n q)

theorem mem_clL_lt {n d E A u q : ℕ} (h : q ∈ clL n d E A u) : q < mOf E n := by
  unfold clL at h
  exact List.mem_range.1 (List.mem_filter.1 h).1

/-- The candidate positions as a list of positions. -/
def clF (n d E A u : ℕ) : List (Fin (mOf E n)) :=
  (clL n d E A u).pmap (fun q hq => ⟨q, hq⟩) fun _ => mem_clL_lt

theorem clF_length (n d E A u : ℕ) : (clF n d E A u).length = (clL n d E A u).length := List.length_pmap

theorem clF_get (n d E A u i : ℕ) (hi : i < (clF n d E A u).length) :
    ((clF n d E A u)[i] : ℕ) = (clL n d E A u)[i]'(by rw [← clF_length]; exact hi) := by
  simp [clF, List.getElem_pmap]

/-! ### The coin program as a triple -/

/-- The inputs of the coin program. -/
structure CoinIn (n d E A u t k j : ℕ) (τ : St 40 6) : Prop where
  hin : PIn n d E A u τ
  ht : τ.s 25 = t
  hk : τ.s 26 = k
  hj : τ.s 37 = j

/-- The β* parameters at a node, for precision `j`. -/
def coinP (c₀ E n j : ℕ) : BP := bP c₀ (mOf E n) (cbP (mOf E n) j)

/-- The number of rounds. -/
def coinT (c₀ E n j : ℕ) : ℕ := bT c₀ (mOf E n) (cbP (mOf E n) j) + 1

/-- The coin value computed by `cbProg`. -/
def coinVal (c₀ n d E A u t k j : ℕ) (ht : t < (clF n d E A u).length) : ℕ :=
  cbA (wX (coinP c₀ E n j).Q (coinP c₀ E n j).N (iterT (coinP c₀ E n j) (yOf n d E A) (coinT c₀ E n j)))
    ((clF n d E A u)[t]) ((clF n d E A u).drop (t + 1)) k j

/-- The side conditions of the coin program. -/
structure CoinOK (c₀ n d E A u t k j O L : ℕ) : Prop where
  pOK : ParseOK n d E A u O L
  rOK : ParOK c₀ (mOf E n) j O
  bOK : BetaOK (coinP c₀ E n j) (mOf E n) n O L
  hT : coinT c₀ E n j < O
  hdn : d ≤ n
  cOK : CbOK (coinP c₀ E n j).Q (coinP c₀ E n j).N (2 ^ (coinP c₀ E n j).W) j n O L (mOf E n)
  ht : t < (clF n d E A u).length
  hk1 : 1 ≤ k
  hkc : k ≤ (clF n d E A u).length - t

/-- The operation count of the coin program. -/
def coinS (c₀ n d E A u k j L : ℕ) : ℕ :=
  parseS L n + (parS c₀ (mOf E n) j + (betaS (coinP c₀ E n j) (mOf E n) L (coinT c₀ E n j) +
    cbS L (coinP c₀ E n j).N (clF n d E A u).length k))

theorem clL_length_le (n d E A u : ℕ) : (clL n d E A u).length ≤ mOf E n := by
  unfold clL mOf; exact (List.length_filter_le _ _).trans (by simp)

/-- **The coin program as a triple.** -/
theorem cbProg_HT {c₀ n d E A u t k j O L : ℕ} (B : CoinOK c₀ n d E A u t k j O L) :
    HT O L (CoinIn n d E A u t k j) (cbProg c₀) (fun τ' => τ'.s 37 = coinVal c₀ n d E A u t k j B.ht)
      (coinS c₀ n d E A u k j L) := by
  have hO1 : 1 ≤ O := B.pOK.O1
  set m := mOf E n with hm
  set y := yOf n d E A with hy
  set P := coinP c₀ E n j with hP
  set T := coinT c₀ E n j with hT
  set cl := clF n d E A u with hcl
  have hmn : m ≤ n := resL_len_le E n
  have hcm : cl.length ≤ m := by rw [hcl, clF_length]; exact clL_length_le n d E A u
  -- 1. the node reader, framing the inputs `t, k, j`
  have h1 := (parseP_HT (L := L) B.pOK).frame (R := fun τ => τ.s 25 = t ∧ τ.s 26 = k ∧ τ.s 37 = j)
    (fun σ hσ => ⟨(exec_s_frame 25 parseP σ (by decide)).trans hσ.1,
      (exec_s_frame 26 parseP σ (by decide)).trans hσ.2.1, (exec_s_frame 37 parseP σ (by decide)).trans hσ.2.2⟩)
  -- 2. the parameters, framing the arrays and `24–26`
  have hw : ∀ x, (parP c₀).wS x = (parP 0).wS x := fun x => rfl
  have hwA : ∀ B, (parP c₀).wA B = (parP 0).wA B := fun B => rfl
  have h2 := (parP_HT (L := L) B.rOK).frame (R := fun τ => (∀ q < m, τ.A 0 q = rdY n d E A (resR E n q)) ∧
      τ.s 24 = (clL n d E A u).length ∧ (∀ i (hi : i < (clL n d E A u).length), τ.A 3 i = (clL n d E A u)[i]) ∧
      τ.s 25 = t ∧ τ.s 26 = k)
    (fun σ hσ => by
      have fA : ((parP c₀).exec σ).A = σ.A := funext fun B => exec_A_frame B (parP c₀) σ (by
        rw [hwA]; fin_cases B <;> decide)
      refine ⟨fun q hq => by rw [fA]; exact hσ.1 q hq, ?_, fun i hi => by rw [fA]; exact hσ.2.2.1 i hi, ?_, ?_⟩
      · rw [exec_s_frame 24 (parP c₀) σ (by rw [hw]; decide)]; exact hσ.2.1
      · rw [exec_s_frame 25 (parP c₀) σ (by rw [hw]; decide)]; exact hσ.2.2.2.1
      · rw [exec_s_frame 26 (parP c₀) σ (by rw [hw]; decide)]; exact hσ.2.2.2.2)
  -- 3. β*, renamed, framing `24–27` and array `3`
  have h3 := (betaP_HT (L := L) P y T B.bOK B.hT (fun q => (rdY_le _ _ _ _ _).trans B.hdn)).rename fB_inj gB_inj
    (R := fun τ => τ.s 24 = (clL n d E A u).length ∧
      (∀ i (hi : i < (clL n d E A u).length), τ.A 3 i = (clL n d E A u)[i]) ∧ τ.s 25 = t ∧ τ.s 26 = k ∧
      τ.s 27 = 2 ^ (j + 1))
    (fun τ σ hτ => ⟨by rw [push_s_out τ σ (fB_out 24 (by decide))]; exact hτ.1,
      fun i hi => by rw [push_A_out τ σ (gB_out 3 (by decide))]; exact hτ.2.1 i hi,
      by rw [push_s_out τ σ (fB_out 25 (by decide))]; exact hτ.2.2.1,
      by rw [push_s_out τ σ (fB_out 26 (by decide))]; exact hτ.2.2.2.1,
      by rw [push_s_out τ σ (fB_out 27 (by decide))]; exact hτ.2.2.2.2⟩)
  -- 4. the coin value
  have hZ : ∀ i, iterT P y T i ≤ 2 ^ P.W := iterT_le P y B.bOK.hLq T
  have h4 := cbVal_HT (L := L) B.cOK (iterT P y T) hZ cl (hcm.trans hmn) t k B.ht B.hk1 B.hkc
  -- composition
  refine (HT.seq hO1 (h1.pre fun τ h => ⟨h.hin, h.ht, h.hk, h.hj⟩) (HT.seq hO1 (h2.pre fun τ h => ?_)
    (HT.seq hO1 (h3.pre fun τ h => ?_) (h4.pre fun τ h => ?_)))).weaken le_rfl
  · obtain ⟨⟨hin, h0, hyA, h24, h3A⟩, h25, h26, h37⟩ := h
    exact ⟨⟨h0, h37⟩, hyA, h24, h3A, h25, h26⟩
  · obtain ⟨hpar, hyA, h24, h3A, h25, h26⟩ := h
    refine ⟨⟨hpar.h0, hpar.hQ, hpar.hN, hpar.hW, hpar.hH, hpar.hL, hpar.hT, fun i hi => hyA i hi⟩,
      h24, h3A, h25, h26, hpar.hJ⟩
  · obtain ⟨⟨hrd, hu⟩, h24, h3A, h25, h26, h27⟩ := h
    refine ⟨hrd.hQ, hrd.hN, ?_, h25, h26, h27, fun i hi => hu i hi, fun i hi => ?_⟩
    · rw [h24, hcl, clF_length]
    · rw [h3A i (by rw [← clF_length]; exact hi), clF_get]

end HL

end RM

end RegularSampling
