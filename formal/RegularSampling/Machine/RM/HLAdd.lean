/-
  Certified numerics on the machine: adding a candidate to the proposed neighbourhood, in HL.

  `addP = parseP; addTail` (layout of `HLCB`): read the node, then with `t` in variable `25` and the set code `S` in
  variable `10`, write `S + 2^v` into variable `11`, where `v` is the vertex of the `t`-th candidate position. `addP_HT`
  is its triple.
-/
import RegularSampling.Machine.RM.HLCoinBound

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

theorem parseP_A5 {n d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) :
    ∀ p (hp : p < (resL E n).length), (parseP.exec τ).A 5 p = (resL E n)[p] := by
  intro p hp
  show ((HS.seq degB clB).exec (resB.exec τ)).A 5 p = _
  rw [exec_A_frame 5 (.seq degB clB) _ (by decide)]
  exact (resB_exec τ h).2.2 p hp

/-- `p := A₃[t]; v := A₅[p]; w := 2^v; S' := S + w`. -/
def addTail : HS 40 6 :=
  .seq (.get 1 3 (.v 25)) (.seq (.get 2 5 (.v 1)) (.seq (powB 2 2 3 4) (.op 11 .add (.v 10) (.v 3))))

/-- **The adder.** -/
def addP : HS 40 6 := .seq parseP addTail

/-- The `t`-th candidate position. -/
def candP (n d E A u t : ℕ) : ℕ := (clL n d E A u).getD t 0

/-- The vertex of the `t`-th candidate position. -/
def candV (n d E A u t : ℕ) : ℕ := (resL E n).getD (candP n d E A u t) 0

theorem candP_lt {n d E A u t : ℕ} (ht : t < (clL n d E A u).length) : candP n d E A u t < (resL E n).length := by
  unfold candP
  rw [List.getD_eq_getElem _ _ ht]
  exact mem_clL_lt (List.getElem_mem ht)

theorem candV_lt {n d E A u t : ℕ} (ht : t < (clL n d E A u).length) : candV n d E A u t < n := by
  unfold candV
  rw [List.getD_eq_getElem _ _ (candP_lt ht)]
  exact resL_lt _ (List.getElem_mem _)

theorem addTail_HT {O L : ℕ} (hO1 : 1 ≤ O) (hO2 : 2 < O) {t S p vtx : ℕ} (htL : t < L) (hpL : p < L)
    (hSO : S + 2 ^ vtx < O) :
    HT O L (fun σ => σ.s 25 = t ∧ σ.s 10 = S ∧ σ.A 3 t = p ∧ σ.A 5 p = vtx) addTail
      (fun σ => σ.s 11 = (S : ℤ) + 2 ^ vtx) (100 + 12 * L + (100 + 12 * L + (100 + vtx * 92 + 80))) := by
  have hvO : vtx < O := by
    have := Nat.lt_two_pow_self (n := vtx); omega
  have h2v : 2 ^ vtx < O := by omega
  have h1 : HT O L (fun σ => σ.s 25 = t ∧ σ.s 10 = S ∧ σ.A 3 t = p ∧ σ.A 5 p = vtx) (.get 1 3 (.v 25))
      (fun σ => σ.s 1 = p ∧ σ.s 10 = S ∧ σ.A 5 p = vtx) (100 + 12 * L) :=
    HT.get (a := 40) (b := 6) 1 3 (Arg.ok_v 25) fun σ _ hp => by
      obtain ⟨e25, e10, e3, e5⟩ := hp
      refine ⟨by simp [Arg.eval, e25], by simp [Arg.eval, e25]; omega, ?_⟩
      simp [setS, Arg.eval, e25, e10, e3, e5]
  have h2 : HT O L (fun σ => σ.s 1 = p ∧ σ.s 10 = S ∧ σ.A 5 p = vtx) (.get 2 5 (.v 1))
      (fun σ => σ.s 2 = vtx ∧ σ.s 10 = S) (100 + 12 * L) :=
    HT.get (a := 40) (b := 6) 2 5 (Arg.ok_v 1) fun σ _ hp => by
      obtain ⟨e1, e10, e5⟩ := hp
      refine ⟨by simp [Arg.eval, e1], by simp [Arg.eval, e1]; omega, ?_⟩
      simp [setS, Arg.eval, e1, e10, e5]
  have h3 : HT O L (fun σ => σ.s 2 = vtx ∧ σ.s 10 = S) (powB 2 2 3 4)
      (fun σ => σ.s 3 = (2 : ℤ) ^ vtx ∧ σ.s 10 = S) (100 + vtx * 92) :=
    HT.of (fun σ hg hp => powB_safe hO1 2 (by norm_num) (by omega) (e := 2) (y := 3) (i := 4) (by decide) (by decide) (by decide) σ hg vtx hp.1
        (by exact_mod_cast h2v) (by exact_mod_cast hvO))
      (fun σ hp => by
        have r := powB_exec 2 (e := 2) (y := 3) (i := 4) (by decide) (by decide) (by decide) σ vtx hp.1
        exact ⟨r.1, (r.2.1 10 (by decide) (by decide)).trans hp.2⟩)
      (fun σ hp => powB_steps L 2 (e := 2) (y := 3) (i := 4) (by decide) (by decide) σ vtx hp.1)
  have h4 : HT O L (fun σ => σ.s 3 = (2 : ℤ) ^ vtx ∧ σ.s 10 = S) (.op 11 .add (.v 10) (.v 3))
      (fun σ => σ.s 11 = (S : ℤ) + 2 ^ vtx) 80 :=
    HT.op (a := 40) (b := 6) 11 .add (Arg.ok_v 10) (Arg.ok_v 3) fun σ _ hp => by
      obtain ⟨e3, e10⟩ := hp
      refine ⟨?_, fun h => absurd h not_divmod_add, ?_⟩
      · simp only [Op.f, Arg.eval, e3, e10]
        rw [abs_lt]; constructor
        · have : (0 : ℤ) ≤ (S : ℤ) + 2 ^ vtx := by positivity
          omega
        · exact_mod_cast hSO
      · simp [setS, Op.f, Arg.eval, e3, e10]
  exact HT.seq hO1 h1 (HT.seq hO1 h2 (HT.seq hO1 h3 h4))

/-- The side conditions of the adder. -/
structure AddOK (n d E A u t S O L : ℕ) : Prop where
  pOK : ParseOK n d E A u O L
  ht : t < (clL n d E A u).length
  hS : S + 2 ^ n < O

/-- The adder's operation count. -/
def addS (L n : ℕ) : ℕ := parseS L n + (100 + 12 * L + (100 + 12 * L + (100 + n * 92 + 80)))

/-- **The adder as a triple.** -/
theorem addP_HT {n d E A u t S O L : ℕ} (B : AddOK n d E A u t S O L) :
    HT O L (fun τ => PIn n d E A u τ ∧ τ.s 25 = t ∧ τ.s 10 = S) addP
      (fun τ' => τ'.s 11 = (S : ℤ) + 2 ^ candV n d E A u t) (addS L n) := by
  have hO1 := B.pOK.O1
  have hcl := B.ht
  have hmn : (resL E n).length ≤ n := resL_len_le E n
  have hcm : (clL n d E A u).length ≤ (resL E n).length := clL_length_le n d E A u
  have hpl := candP_lt hcl
  have hvn := candV_lt hcl
  have hnL := B.pOK.hnL
  have h1 : HT O L (fun τ => PIn n d E A u τ ∧ τ.s 25 = t ∧ τ.s 10 = S) parseP
      (fun σ => σ.s 25 = t ∧ σ.s 10 = S ∧ σ.A 3 t = candP n d E A u t ∧
        σ.A 5 (candP n d E A u t) = candV n d E A u t) (parseS L n) :=
    HT.of (fun τ hg h => parseP_safe B.pOK τ hg h.1)
      (fun τ h => by
        obtain ⟨-, -, -, -, hA3⟩ := parseP_exec τ h.1
        refine ⟨(exec_s_frame 25 parseP τ (by decide)).trans h.2.1, (exec_s_frame 10 parseP τ (by decide)).trans h.2.2,
          ?_, ?_⟩
        · rw [hA3 t hcl]; unfold candP; rw [List.getD_eq_getElem _ _ hcl]
        · rw [parseP_A5 τ h.1 _ hpl]; unfold candV; rw [List.getD_eq_getElem _ _ hpl])
      (fun τ h => parseP_steps L τ h.1)
  have h2 := addTail_HT (L := L) hO1 (by have := B.pOK.hn; omega) (t := t) (S := S) (p := candP n d E A u t)
    (vtx := candV n d E A u t) (by omega) (by omega)
    (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hvn.le; have := B.hS; omega)
  refine (HT.seq hO1 h1 h2).weaken ?_
  unfold addS
  have := Nat.mul_le_mul_right 92 hvn.le
  omega

end HL

end RM

end RegularSampling
