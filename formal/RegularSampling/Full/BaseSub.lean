/-
  Lemma BASE on the machine: the subroutines on the scratch block.

  * `bChildL`: for a vector `X` (base `B`, entries `dg B X l`) of length `kk + 1` and a mask, the validity flag of the
    mask as a neighbourhood of entry `0` (`vdF`) and the child vector `decN (dg B X) mask` of length `kk`.
-/
import RegularSampling.Full.BaseLayout

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseCount

noncomputable section

/-- Closing register bounds of BASE states. -/
macro "btac" : tactic => `(tactic| (with_reducible apply msz_bstate_le) <;> (first | with_reducible assumption |
  ((with_reducible apply msz_gS_le); simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true];
    (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega)) |
  ((with_reducible apply msz_kS_le); simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true];
    (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega))))

/-- Digit `l` of `X` in base `B`. -/
def dg (B X l : ℕ) : ℕ := X / B ^ l % B

/-- The set bits `l < i` of the mask at which the next entry is `0`. -/
def badF (B X mask i : ℕ) : ℕ := ∑ l ∈ Finset.range i, mask / 2 ^ l % 2 * (decide (dg B X (l + 1) = 0)).toNat

/-- The validity flag of a mask. -/
def vdF (B X kk mask : ℕ) : ℕ := (decide (pc kk mask = dg B X 0)).toNat * (decide (badF B X mask kk = 0)).toNat

theorem div_pow_succ' (X B i : ℕ) : X / B ^ i / B = X / B ^ (i + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

theorem pc_succ (i mask : ℕ) : pc (i + 1) mask = pc i mask + mask / 2 ^ i % 2 := by
  unfold pc; rw [Finset.sum_range_succ]

theorem badF_succ (B X mask i : ℕ) :
    badF B X mask (i + 1) = badF B X mask i + mask / 2 ^ i % 2 * (decide (dg B X (i + 1) = 0)).toNat := by
  unfold badF; rw [Finset.sum_range_succ]

theorem pc_le (i mask : ℕ) : pc i mask ≤ i := by
  unfold pc
  calc ∑ l ∈ Finset.range i, mask / 2 ^ l % 2 ≤ ∑ _l ∈ Finset.range i, 1 :=
        Finset.sum_le_sum fun l _ => bit_le_one mask l
    _ = i := by simp

theorem badF_le (B X mask i : ℕ) : badF B X mask i ≤ i := by
  unfold badF
  calc ∑ l ∈ Finset.range i, mask / 2 ^ l % 2 * (decide (dg B X (l + 1) = 0)).toNat ≤ ∑ _l ∈ Finset.range i, 1 :=
        Finset.sum_le_sum fun l _ => by
          have := bit_le_one mask l
          have : (decide (dg B X (l + 1) = 0)).toNat ≤ 1 := Bool.toNat_le _
          nlinarith
    _ = i := by simp

theorem dg_lt {B : ℕ} (hB : 1 ≤ B) (X l : ℕ) : dg B X l < B := Nat.mod_lt _ (by omega)

theorem decN_dg_lt {B : ℕ} (hB : 1 ≤ B) (X mask l : ℕ) : BaseCount.decN (dg B X) mask l < B := by
  unfold BaseCount.decN; have := dg_lt hB X (l + 1); omega

theorem arr_decN_lt {B : ℕ} (hB : 1 ≤ B) (X mask i : ℕ) : arr B (BaseCount.decN (dg B X) mask) i < B ^ i :=
  arr_le (fun t _ => decN_dg_lt hB X mask t) hB

theorem vdF_le (B X kk mask : ℕ) : vdF B X kk mask ≤ 1 := by
  unfold vdF
  have := Bool.toNat_le (decide (pc kk mask = dg B X 0))
  have := Bool.toNat_le (decide (badF B X mask kk = 0))
  nlinarith

/-- **The validity flag** is the mask's validity. -/
theorem vdF_ne_zero_iff (B X kk mask : ℕ) : vdF B X kk mask ≠ 0 ↔
    (pc kk mask = dg B X 0 ∧ ∀ i < kk, mask / 2 ^ i % 2 = 1 → 1 ≤ dg B X (i + 1)) := by
  have hb : badF B X mask kk = 0 ↔ ∀ i < kk, mask / 2 ^ i % 2 = 1 → 1 ≤ dg B X (i + 1) := by
    unfold badF
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h i hi hb1
      have := h i (Finset.mem_range.2 hi)
      rw [hb1, one_mul] at this
      by_contra h3
      have h0 : dg B X (i + 1) = 0 := by omega
      simp [h0] at this
    · intro h i hi
      have hb := bit_le_one mask i
      by_cases hb1 : mask / 2 ^ i % 2 = 1
      · have := h i (Finset.mem_range.1 hi) hb1
        have : decide (dg B X (i + 1) = 0) = false := decide_eq_false (by omega)
        rw [this]; simp
      · have : mask / 2 ^ i % 2 = 0 := by omega
        rw [this, zero_mul]
  unfold vdF
  rw [← hb]
  by_cases h1 : pc kk mask = dg B X 0 <;> by_cases h2 : badF B X mask kk = 0 <;> simp [h1, h2]

/-- One step of the child scan. -/
def bChildBody : LS NBB :=
  .seq (.assign (KX 15) (emod (ev (KX 4)) (ec 2))) (.seq (.assign (KX 16) (emod (ev (KX 10)) (ev (KX 0)))) (.seq (.assign (KX 11) (eadd (ev (KX 11)) (ev (KX 15)))) (.seq (.assign (KX 12) (eadd (ev (KX 12)) (emul (ev (KX 15)) (eeqz (ev (KX 16)))))) (.seq (.assign (KX 13) (eadd (ev (KX 13)) (emul (esub (ev (KX 16)) (ev (KX 15))) (ev (KX 14))))) (.seq (.assign (KX 14) (emul (ev (KX 14)) (ev (KX 0)))) (.seq (.assign (KX 4) (ediv (ev (KX 4)) (ec 2))) (.seq (.assign (KX 10) (ediv (ev (KX 10)) (ev (KX 0)))) (.seq (.assign (KX 15) (ec 0)) (.assign (KX 16) (ec 0))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bChildBody {V B km kk X mask cs z len pw2 cc vv p2 zs tv tp e1 q1 q2 : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ} {i : ℕ} (hi : i < kk)
    (hB : 1 ≤ B) (hV : B ^ (kk + 1) ≤ V) (hX : X ≤ V) (hmask : mask ≤ V) (hkV : kk ≤ V) (hkm : km ≤ V)
    (hp : ∀ x ∈ [cs, z, len, pw2, cc, vv, p2, zs, tv, tp, e1, q1, q2], x ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run bChildBody
      (bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) 0 0 0 cc vv p2 zs tv tp e1 q1 q2))
      (bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ ((i + 1) + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) 0 0 0 cc vv p2 zs tv tp e1 q1 q2))
      600 (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hp
  obtain ⟨hcs, hz, hlen, hpw2, hcc, hvv, hp2, hzs, htv, htp, he1, hq1, hq2⟩ := hp
  have hBV : B ≤ V := (Nat.le_self_pow (n := kk + 1) (by omega) B).trans hV
  have hpowi : B ^ i ≤ V := (Nat.pow_le_pow_right hB (by omega)).trans hV
  have hpowi1 : B ^ (i + 1) ≤ V := (Nat.pow_le_pow_right hB (by omega)).trans hV
  have h1 : mask / 2 ^ i ≤ V := (Nat.div_le_self _ _).trans hmask
  have h2 : X / B ^ (i + 1) ≤ V := (Nat.div_le_self _ _).trans hX
  have h3 : dg B X 0 ≤ V := (dg_lt hB X 0).le.trans hBV
  have h4 : pc i mask ≤ V := (pc_le i mask).trans (by omega)
  have h5 : badF B X mask i ≤ V := (badF_le B X mask i).trans (by omega)
  have h6 : arr B (BaseCount.decN (dg B X) mask) i ≤ V := (arr_decN_lt hB X mask i).le.trans hpowi
  have h7 : mask / 2 ^ i % 2 ≤ V := (bit_le_one mask i).trans (by omega)
  have h8 : dg B X (i + 1) ≤ V := (dg_lt hB X (i + 1)).le.trans hBV
  have h9 : pc (i + 1) mask ≤ V := (pc_le (i + 1) mask).trans (by omega)
  have h10 : badF B X mask (i + 1) ≤ V := (badF_le B X mask (i + 1)).trans (by omega)
  have h11 : arr B (BaseCount.decN (dg B X) mask) (i + 1) ≤ V := (arr_decN_lt hB X mask (i + 1)).le.trans hpowi1
  have h12 : mask / 2 ^ (i + 1) ≤ V := (Nat.div_le_self _ _).trans hmask
  have h13 : X / B ^ (i + 1 + 1) ≤ V := (Nat.div_le_self _ _).trans hX
  have c1 := (LS.Run.assign (a := NBB) (KX 15) (emod (ev (KX 4)) (ec 2)) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 16) (emod (ev (KX 10)) (ev (KX 0))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (KX 11) (eadd (ev (KX 11)) (ev (KX 15))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp; rw [pc_succ] <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (KX 12) (eadd (ev (KX 12)) (emul (ev (KX 15)) (eeqz (ev (KX 16))))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp; rw [badF_succ] <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (KX 13) (eadd (ev (KX 13)) (emul (esub (ev (KX 16)) (ev (KX 15))) (ev (KX 14)))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp; rw [arr_succ] <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (KX 14) (emul (ev (KX 14)) (ev (KX 0))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ i) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp; rw [pow_succ] <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 4) (ediv (ev (KX 4)) (ec 2)) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp; rw [div_pow_succ'] <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 10) (ediv (ev (KX 10)) (ev (KX 0))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1 + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp; rw [div_pow_succ'] <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (KX 15) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1 + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) (mask / 2 ^ i % 2) (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1 + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) 0 (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (KX 16) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1 + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) 0 (dg B X (i + 1)) 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ (i + 1)) cs z len pw2 (dg B X 0) (X / B ^ (i + 1 + 1)) (pc (i + 1) mask) (badF B X mask (i + 1)) (arr B (BaseCount.decN (dg B X) mask) (i + 1)) (B ^ (i + 1)) 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10)))))))))).mono (by omega) le_rfl

/-- **The child of a mask**: validity flag and child vector. -/
def bChildL : LS NBB :=
  .seq (.assign (KX 9) (emod (ev (KX 3)) (ev (KX 0)))) (.seq (.assign (KX 10) (ediv (ev (KX 3)) (ev (KX 0)))) (.seq (.assign (KX 14) (ec 1)) (.seq (.rep (ev (KX 2)) bChildBody) (.seq (.assign (KX 17) (emul (eeq (ev (KX 11)) (ev (KX 9))) (eeqz (ev (KX 12))))) (.seq (.assign (KX 9) (ec 0)) (.seq (.assign (KX 10) (ec 0)) (.seq (.assign (KX 4) (ec 0)) (.seq (.assign (KX 11) (ec 0)) (.seq (.assign (KX 12) (ec 0)) (.assign (KX 14) (ec 0)))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bChildL {V B km kk X mask cs z len pw2 cc vv p2 zs tv tp e1 q1 q2 : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ}
    (hB : 1 ≤ B) (hV : B ^ (kk + 1) ≤ V) (hX : X ≤ V) (hmask : mask ≤ V) (hkV : kk ≤ V) (hkm : km ≤ V)
    (hp : ∀ x ∈ [cs, z, len, pw2, cc, vv, p2, zs, tv, tp, e1, q1, q2], x ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run bChildL
      (bstate t g a (kS B km kk X mask cs z len pw2 0 0 0 0 0 0 0 0 0 cc vv p2 zs tv tp e1 q1 q2))
      (bstate t g a (kS B km kk X 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B X) mask) kk) 0 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2))
      (606 * kk + 700) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hp
  obtain ⟨hcs, hz, hlen, hpw2, hcc, hvv, hp2, hzs, htv, htp, he1, hq1, hq2⟩ := hp
  have hBV : B ≤ V := (Nat.le_self_pow (n := kk + 1) (by omega) B).trans hV
  have hV1 : 1 ≤ V := (Nat.one_le_pow _ _ (by omega)).trans hV
  have hpowk : B ^ kk ≤ V := (Nat.pow_le_pow_right hB (by omega)).trans hV
  have h1 : X % B ≤ V := (Nat.mod_lt _ (by omega)).le.trans hBV
  have h2 : X / B ≤ V := (Nat.div_le_self _ _).trans hX
  have h3 : mask / 2 ^ kk ≤ V := (Nat.div_le_self _ _).trans hmask
  have h4 : X / B ^ (kk + 1) ≤ V := (Nat.div_le_self _ _).trans hX
  have h5 : dg B X 0 ≤ V := (dg_lt hB X 0).le.trans hBV
  have h6 : pc kk mask ≤ V := (pc_le kk mask).trans hkV
  have h7 : badF B X mask kk ≤ V := (badF_le B X mask kk).trans hkV
  have h8 : arr B (BaseCount.decN (dg B X) mask) kk ≤ V := (arr_decN_lt hB X mask kk).le.trans hpowk
  have h9 : vdF B X kk mask ≤ V := (vdF_le B X kk mask).trans hV1
  have c1 := (LS.Run.assign (a := NBB) (KX 9) (emod (ev (KX 3)) (ev (KX 0))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X mask cs z len pw2 0 0 0 0 0 0 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X mask cs z len pw2 (X % B) 0 0 0 0 0 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 10) (ediv (ev (KX 3)) (ev (KX 0))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X mask cs z len pw2 (X % B) 0 0 0 0 0 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X mask cs z len pw2 (X % B) (X / B) 0 0 0 0 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (KX 14) (ec 1) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X mask cs z len pw2 (X % B) (X / B) 0 0 0 0 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X mask cs z len pw2 (X % B) (X / B) 0 0 0 1 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.rep (n := ev (KX 2)) (s := bChildBody) (σ := bstate t g a (kS B km kk X mask cs z len pw2 (X % B) (X / B) 0 0 0 1 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (N := kk)
    (fun i => bstate t g a (kS B km kk X (mask / 2 ^ i) cs z len pw2 (dg B X 0) (X / B ^ (i + 1)) (pc i mask) (badF B X mask i) (arr B (BaseCount.decN (dg B X) mask) i) (B ^ i) 0 0 0 cc vv p2 zs tv tp e1 q1 q2))
    (by simp only [pow_zero, Nat.div_one, zero_add, pow_one, pc, badF, arr, Finset.range_zero, Finset.sum_empty, dg])
    (by bsimp) (fun j hj => run_bChildBody hj hB hV hX hmask hkV hkm (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; exact ⟨hcs, hz, hlen, hpw2, hcc, hvv, hp2, hzs, htv, htp, he1, hq1, hq2⟩) ht hg ha) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 (dg B X 0) (X / B ^ (kk + 1)) (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) rfl
  have c5 := (LS.Run.assign (a := NBB) (KX 17) (emul (eeq (ev (KX 11)) (ev (KX 9))) (eeqz (ev (KX 12)))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 (dg B X 0) (X / B ^ (kk + 1)) (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 0 cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 (dg B X 0) (X / B ^ (kk + 1)) (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (KX 9) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 (dg B X 0) (X / B ^ (kk + 1)) (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 0 (X / B ^ (kk + 1)) (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 10) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 0 (X / B ^ (kk + 1)) (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 0 0 (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 4) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X (mask / 2 ^ kk) cs z len pw2 0 0 (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (KX 11) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 (pc kk mask) (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 0 (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (KX 12) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 0 (badF B X mask kk) (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (KX 14) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B X) mask) kk) (B ^ kk) 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk X 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B X) mask) kk) 0 0 0 (vdF B X kk mask) cc vv p2 zs tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11))))))))))).mono (by simp only [ev, RM.LE.steps]; omega) le_rfl

/-! ### The code of a vector's histogram -/

/-- The number of entries `l < kk` of `Z` (base `B`) equal to `v`. -/
def hcnt (B Z kk v : ℕ) : ℕ := ∑ l ∈ Finset.range kk, if dg B Z l = v then 1 else 0

theorem hcnt_le (B Z l v : ℕ) : hcnt B Z l v ≤ l := by
  unfold hcnt
  calc _ ≤ ∑ _l ∈ Finset.range l, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = l := by simp

theorem hcnt_zero' (B Z v : ℕ) : 2 ^ hcnt B Z 0 v = 1 := by simp [hcnt]

theorem hcnt_step (B Z l v : ℕ) :
    2 ^ hcnt B Z (l + 1) v = 2 ^ hcnt B Z l v + 2 ^ hcnt B Z l v * (decide (Z / B ^ l % B = v)).toNat := by
  unfold hcnt
  rw [Finset.sum_range_succ]
  by_cases h : dg B Z l = v
  · have h' : Z / B ^ l % B = v := h
    rw [if_pos h, decide_eq_true h', pow_succ]; simp; ring
  · have h' : ¬ Z / B ^ l % B = v := h
    rw [if_neg h, decide_eq_false h']; simp

theorem code_step (H : ℕ → ℕ) {km t : ℕ} (ht : t < km) :
    BaseCount.code (t + 1) (fun u => H (km - (t + 1) + u)) =
      2 ^ H (km - (t + 1)) - 1 + 2 * 2 ^ H (km - (t + 1)) * BaseCount.code t (fun u => H (km - t + u)) := by
  rw [BaseCount.code]
  have e : (fun v => H (km - (t + 1) + (v + 1))) = fun u => H (km - t + u) := by
    funext u; congr 1; omega
  simp only [add_zero]
  rw [e]
  have hz : ones (H (km - (t + 1))) = 2 ^ H (km - (t + 1)) - 1 := by
    have := ones_add_one (H (km - (t + 1))); omega
  rw [hz, pow_succ, mul_comm (2 ^ H (km - (t + 1))) 2]

theorem tot_hcnt_le (B Z kk c t : ℕ) : BaseCount.tot t (fun u => hcnt B Z kk (c + u)) ≤ kk := by
  unfold BaseCount.tot hcnt
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _l ∈ Finset.range kk, 1 := Finset.sum_le_sum fun l _ => by
          rw [← Finset.card_filter]
          refine Finset.card_le_one.2 fun a ha b hb => ?_
          simp only [Finset.mem_filter] at ha hb; omega
    _ = kk := by simp

theorem code_hcnt_lt {B Z kk c t km : ℕ} (ht : t ≤ km) : BaseCount.code t (fun u => hcnt B Z kk (c + u)) < 2 ^ (km + kk) :=
  (code_lt t _).trans_le (Nat.pow_le_pow_right (by norm_num) (by have := tot_hcnt_le B Z kk c t; omega))

/-! ### Decoding -/

/-- The decoded length after `q` bits. -/
def decLen (V c q : ℕ) : ℕ := (decList V q c 0).length

/-- The decoded vector after `q` bits, packed in base `B`. -/
def decW (B V c q : ℕ) : ℕ := arr B (fun l => (decList V q c 0).getD l 0) (decList V q c 0).length

theorem decList_succ0 (V q c : ℕ) : decList V (q + 1) c 0 =
    decList V q c 0 ++ (if c / 2 ^ q % 2 = 1 ∧ BaseCount.zc q c < V then [BaseCount.zc q c] else []) := by
  have := decList_succ V q c 0; simpa using this

theorem decLen_succ (V c q : ℕ) :
    decLen V c (q + 1) = decLen V c q + c / 2 ^ q % 2 * (decide (BaseCount.zc q c < V)).toNat := by
  unfold decLen; rw [decList_succ0]
  have hb := bit_le_one c q
  by_cases h1 : c / 2 ^ q % 2 = 1
  · by_cases h2 : BaseCount.zc q c < V
    · rw [if_pos (And.intro h1 h2)]
      simp only [h1, decide_eq_true h2, Bool.toNat_true, List.length_append, List.length_singleton, one_mul]
    · rw [if_neg (fun h : _ ∧ _ => h2 h.2)]
      simp only [decide_eq_false h2, Bool.toNat_false, List.append_nil, mul_zero, add_zero]
  · rw [if_neg (fun h : _ ∧ _ => h1 h.1)]
    simp only [show c / 2 ^ q % 2 = 0 by omega, List.append_nil, zero_mul, add_zero]

theorem decW_succ (B V c q : ℕ) : decW B V c (q + 1) =
    decW B V c q + c / 2 ^ q % 2 * (decide (BaseCount.zc q c < V)).toNat * (BaseCount.zc q c * B ^ decLen V c q) := by
  unfold decW decLen; rw [decList_succ0]
  have hb := bit_le_one c q
  by_cases h1 : c / 2 ^ q % 2 = 1
  · by_cases h2 : BaseCount.zc q c < V
    · rw [if_pos (And.intro h1 h2)]
      simp only [h1, decide_eq_true h2, Bool.toNat_true, List.length_append, List.length_singleton, one_mul]
      exact arr_append_one B (decList V q c 0) (BaseCount.zc q c)
    · rw [if_neg (fun h : _ ∧ _ => h2 h.2)]
      simp only [decide_eq_false h2, Bool.toNat_false, List.append_nil, mul_zero, zero_mul, add_zero]
  · rw [if_neg (fun h : _ ∧ _ => h1 h.1)]
    simp only [show c / 2 ^ q % 2 = 0 by omega, List.append_nil, zero_mul, add_zero]

theorem pow_decLen_succ {B : ℕ} (hB : 1 ≤ B) (V c q : ℕ) : B ^ decLen V c (q + 1) =
    B ^ decLen V c q * (1 + c / 2 ^ q % 2 * (decide (BaseCount.zc q c < V)).toNat * (B - 1)) := by
  rw [decLen_succ]
  have hb := bit_le_one c q
  by_cases h1 : c / 2 ^ q % 2 = 1
  · by_cases h2 : BaseCount.zc q c < V
    · simp only [h1, decide_eq_true h2, Bool.toNat_true, one_mul, pow_succ]
      congr 1; omega
    · simp only [decide_eq_false h2, Bool.toNat_false, mul_zero, add_zero, zero_mul, mul_one]
  · simp only [show c / 2 ^ q % 2 = 0 by omega, zero_mul, add_zero, mul_one]

theorem bzc_succ' (q c : ℕ) : BaseCount.zc (q + 1) c = BaseCount.zc q c + (1 - c / 2 ^ q % 2) := by
  rw [BaseCount.zc_succ]; have := bit_le_one c q; split_ifs <;> omega

theorem bzc_le : ∀ (q c : ℕ), BaseCount.zc q c ≤ q
  | 0, _ => le_rfl
  | q + 1, c => by rw [BaseCount.zc]; have := bzc_le q (c / 2); split_ifs <;> omega

theorem decLen_le (V c q : ℕ) : decLen V c q ≤ q := decList_length_le V q c 0

theorem decW_lt {B V : ℕ} (hVB : V ≤ B) (hB : 1 ≤ B) (c q : ℕ) : decW B V c q < B ^ decLen V c q := by
  unfold decW decLen
  refine arr_le (fun l hl => ?_) hB
  rw [List.getD_eq_getElem _ _ hl]
  exact (decList_lt V q c 0 _ (List.getElem_mem hl)).trans_le hVB

/-! ### Powers by counted loops -/

/-- `dst := b ^ src` by a counted loop. -/
def powLp {a : ℕ} (dst src : Fin a) (b : ℕ) : LS a := .seq (.assign dst (ec 1)) (.rep (ev src) (.assign dst (emul (ec b) (ev dst))))

theorem LS.Run.powLp {a : ℕ} {dst src : Fin a} (hds : dst ≠ src) (b : ℕ) {σ : Fin a → ℕ} {W : ℕ} (hW : msz σ ≤ W)
    (hP : ∀ j ≤ σ src, Nat.size (b ^ j) ≤ W) :
    LS.Run (powLp dst src b) σ (Function.update σ dst (b ^ σ src)) (12 * σ src + 10) W := by
  have h1 := LS.Run.assign dst (ec 1) hW
  have hW1 : msz (Function.update σ dst ((ec 1 : RM.LE a).eval σ)) ≤ W :=
    RM.msz_update_le' hW dst (by simpa using hP 0 (Nat.zero_le _))
  have h2 := LS.Run.rep (n := ev src) (s := .assign dst (emul (ec b) (ev dst)))
    (σ := Function.update σ dst ((ec 1 : RM.LE a).eval σ)) (N := σ src) (S := 6)
    (fun j => Function.update σ dst (b ^ j)) (by simp) (by simp [Function.update_of_ne (Ne.symm hds)])
    (fun j hj => by
      have := LS.Run.assign dst (emul (ec b) (ev dst)) (W := W) (σ := Function.update σ dst (b ^ j))
        (RM.msz_update_le' hW dst (hP j hj.le))
      refine (this.congr_out ?_).mono (by simp [ev, ec, emul, RM.LE.steps]) le_rfl
      rw [Function.update_idem]; simp [pow_succ, mul_comm]) hW1
  refine (h1.seq h2).mono ?_ le_rfl
  simp only [ev, ec, RM.LE.steps]; omega

/-- One entry of the histogram count. -/
def bHistInner : LS NBB :=
  .seq (.assign (KX 20) (eadd (ev (KX 20)) (emul (ev (KX 20)) (eeq (emod (ev (KX 21)) (ev (KX 0))) (ev (KX 19)))))) (.assign (KX 21) (ediv (ev (KX 21)) (ev (KX 0))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bHistInner {V B km kk Zv ccv v Wv mk cs z len pw2 x0 xs cnt bad pz bt xx vd tv tp e1 q1 q2 : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ} {l : ℕ} (hl : l < kk)
    (hB : 1 ≤ B) (hBV : B ≤ V) (hV : 2 ^ (km + kk) ≤ V) (hZ : Zv ≤ V) (hkm : km ≤ V) (hkk : kk ≤ V)
    (hp : ∀ x ∈ [Wv, mk, cs, z, len, pw2, x0, xs, cnt, bad, pz, bt, xx, vd, tv, tp, e1, q1, q2], x ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) (hccv : ccv ≤ V) (hv : v ≤ V) :
    LS.Run bHistInner
      (bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd ccv v (2 ^ hcnt B Zv l v) (Zv / B ^ l) tv tp e1 q1 q2))
      (bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd ccv v (2 ^ hcnt B Zv (l + 1) v) (Zv / B ^ (l + 1)) tv tp e1 q1 q2))
      120 (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hp
  obtain ⟨hWv, hmk, hcs, hz, hlen, hpw2, hx0, hxs, hcn, hbad, hpz, hbt, hxx, hvd, htv, htp, he1, hq1, hq2⟩ := hp
  have hkk2 : 2 ^ kk ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hV
  have h1 : 2 ^ hcnt B Zv l v ≤ V := (Nat.pow_le_pow_right (by norm_num) ((hcnt_le B Zv l v).trans (by omega))).trans hkk2
  have h2 : 2 ^ hcnt B Zv (l + 1) v ≤ V := (Nat.pow_le_pow_right (by norm_num) ((hcnt_le B Zv (l + 1) v).trans (by omega))).trans hkk2
  have h3 : Zv / B ^ l ≤ V := (Nat.div_le_self _ _).trans hZ
  have h4 : Zv / B ^ (l + 1) ≤ V := (Nat.div_le_self _ _).trans hZ
  have c1 := (LS.Run.assign (a := NBB) (KX 20) (eadd (ev (KX 20)) (emul (ev (KX 20)) (eeq (emod (ev (KX 21)) (ev (KX 0))) (ev (KX 19))))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd ccv v (2 ^ hcnt B Zv l v) (Zv / B ^ l) tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd ccv v (2 ^ hcnt B Zv (l + 1) v) (Zv / B ^ l) tv tp e1 q1 q2)) (by bsimp; rw [hcnt_step] <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 21) (ediv (ev (KX 21)) (ev (KX 0))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd ccv v (2 ^ hcnt B Zv (l + 1) v) (Zv / B ^ l) tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd ccv v (2 ^ hcnt B Zv (l + 1) v) (Zv / B ^ (l + 1)) tv tp e1 q1 q2)) (by bsimp; rw [div_pow_succ'] <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2)).mono (by omega) le_rfl

/-- One value of the histogram, from the top: `cc := ones (h v) + 2^(h v + 1) cc`. -/
def bHistOuter : LS NBB :=
  .seq (.assign (KX 19) (esub (ev (KX 19)) (ec 1))) (.seq (.assign (KX 20) (ec 1)) (.seq (.assign (KX 21) (ev (KX 13))) (.seq (.rep (ev (KX 2)) bHistInner) (.seq (.assign (KX 18) (eadd (esub (ev (KX 20)) (ec 1)) (emul (emul (ec 2) (ev (KX 20))) (ev (KX 18))))) (.seq (.assign (KX 20) (ec 0)) (.assign (KX 21) (ec 0)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bHistOuter {V B km kk Zv Wv mk cs z len pw2 x0 xs cnt bad pz bt xx vd tv tp e1 q1 q2 : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ} {i : ℕ} (hi : i < km)
    (hB : 1 ≤ B) (hBV : B ≤ V) (hV : 2 ^ (km + kk) ≤ V) (hZ : Zv ≤ V) (hkm : km ≤ V) (hkk : kk ≤ V)
    (hp : ∀ x ∈ [Wv, mk, cs, z, len, pw2, x0, xs, cnt, bad, pz, bt, xx, vd, tv, tp, e1, q1, q2], x ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run bHistOuter
      (bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - i) 0 0 tv tp e1 q1 q2))
      (bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u))) (km - (i + 1)) 0 0 tv tp e1 q1 q2))
      (126 * kk + 400) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hp
  obtain ⟨hWv, hmk, hcs, hz, hlen, hpw2, hx0, hxs, hcn, hbad, hpz, hbt, hxx, hvd, htv, htp, he1, hq1, hq2⟩ := hp
  have hkk2 : 2 ^ kk ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hV
  have hcc0 : BaseCount.code i (fun u => hcnt B Zv kk (km - i + u)) ≤ V := (code_hcnt_lt (by omega)).le.trans hV
  have hcc1 : BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u)) ≤ V := (code_hcnt_lt (by omega)).le.trans hV
  have h1 : 2 ^ hcnt B Zv kk (km - (i + 1)) ≤ V := (Nat.pow_le_pow_right (by norm_num) (hcnt_le B Zv kk _)).trans hkk2
  have h2 : 2 ^ hcnt B Zv 0 (km - (i + 1)) ≤ V := by rw [hcnt_zero']; exact (Nat.one_le_two_pow).trans hkk2
  have h3 : Zv / B ^ 0 ≤ V := (Nat.div_le_self _ _).trans hZ
  have h4 : Zv / B ^ kk ≤ V := (Nat.div_le_self _ _).trans hZ
  have h5 : km - i ≤ V := by omega
  have h6 : km - (i + 1) ≤ V := by omega
  have c1 := (LS.Run.assign (a := NBB) (KX 19) (esub (ev (KX 19)) (ec 1)) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - i) 0 0 tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) 0 0 tv tp e1 q1 q2)) (by bsimp; rw [Nat.sub_sub] <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 20) (ec 1) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) 0 0 tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv 0 (km - (i + 1))) 0 tv tp e1 q1 q2)) (by bsimp; rw [hcnt_zero'] <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (KX 21) (ev (KX 13)) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv 0 (km - (i + 1))) 0 tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv 0 (km - (i + 1))) (Zv / B ^ 0) tv tp e1 q1 q2)) (by bsimp; rw [pow_zero, Nat.div_one] <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.rep (n := ev (KX 2)) (s := bHistInner) (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv 0 (km - (i + 1))) (Zv / B ^ 0) tv tp e1 q1 q2)) (N := kk)
    (fun l => bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv l (km - (i + 1))) (Zv / B ^ l) tv tp e1 q1 q2))
    rfl (by bsimp) (fun j hj => run_bHistInner hj hB hBV hV hZ hkm hkk (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; exact ⟨hWv, hmk, hcs, hz, hlen, hpw2, hx0, hxs, hcn, hbad, hpz, hbt, hxx, hvd, htv, htp, he1, hq1, hq2⟩) ht hg ha hcc0 (by omega)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv kk (km - (i + 1))) (Zv / B ^ kk) tv tp e1 q1 q2)) rfl
  have c5 := (LS.Run.assign (a := NBB) (KX 18) (eadd (esub (ev (KX 20)) (ec 1)) (emul (emul (ec 2) (ev (KX 20))) (ev (KX 18)))) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - (i + 1)) (2 ^ hcnt B Zv kk (km - (i + 1))) (Zv / B ^ kk) tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u))) (km - (i + 1)) (2 ^ hcnt B Zv kk (km - (i + 1))) (Zv / B ^ kk) tv tp e1 q1 q2)) (by bsimp; rw [code_step _ hi] <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (KX 20) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u))) (km - (i + 1)) (2 ^ hcnt B Zv kk (km - (i + 1))) (Zv / B ^ kk) tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u))) (km - (i + 1)) 0 (Zv / B ^ kk) tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 21) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u))) (km - (i + 1)) 0 (Zv / B ^ kk) tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code (i + 1) (fun u => hcnt B Zv kk (km - (i + 1) + u))) (km - (i + 1)) 0 0 tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7))))))).mono (by simp only [ev, RM.LE.steps]; omega) le_rfl

/-- **The BaseCount.code of the histogram** of the vector `Z` of length `kk`, on the values below `km`. -/
def bHistL : LS NBB :=
  .seq (.assign (KX 19) (ev (KX 1))) (.rep (ev (KX 1)) bHistOuter)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bHistL {V B km kk Zv Wv mk cs z len pw2 x0 xs cnt bad pz bt xx vd tv tp e1 q1 q2 : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ}
    (hB : 1 ≤ B) (hBV : B ≤ V) (hV : 2 ^ (km + kk) ≤ V) (hZ : Zv ≤ V) (hkm : km ≤ V) (hkk : kk ≤ V)
    (hp : ∀ x ∈ [Wv, mk, cs, z, len, pw2, x0, xs, cnt, bad, pz, bt, xx, vd, tv, tp, e1, q1, q2], x ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run bHistL
      (bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd 0 0 0 0 tv tp e1 q1 q2))
      (bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code km (fun u => hcnt B Zv kk u)) 0 0 0 tv tp e1 q1 q2))
      (km * (126 * kk + 400 + 6) + 100) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hp
  obtain ⟨hWv, hmk, hcs, hz, hlen, hpw2, hx0, hxs, hcn, hbad, hpz, hbt, hxx, hvd, htv, htp, he1, hq1, hq2⟩ := hp
  have hkk2 : 2 ^ kk ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hV
  have c1 := (LS.Run.assign (a := NBB) (KX 19) (ev (KX 1)) (W := Nat.size V)
    (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd 0 0 0 0 tv tp e1 q1 q2)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd 0 km 0 0 tv tp e1 q1 q2)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.rep (n := ev (KX 1)) (s := bHistOuter) (σ := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd 0 km 0 0 tv tp e1 q1 q2)) (N := km)
    (fun i => bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code i (fun u => hcnt B Zv kk (km - i + u))) (km - i) 0 0 tv tp e1 q1 q2))
    (by simp only [Nat.sub_zero, BaseCount.code]) (by bsimp) (fun j hj => run_bHistOuter hj hB hBV hV hZ hkm hkk (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; exact ⟨hWv, hmk, hcs, hz, hlen, hpw2, hx0, hxs, hcn, hbad, hpz, hbt, hxx, hvd, htv, htp, he1, hq1, hq2⟩) ht hg ha) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km kk Wv mk cs z len pw2 x0 xs cnt bad Zv pz bt xx vd (BaseCount.code km (fun u => hcnt B Zv kk u)) 0 0 0 tv tp e1 q1 q2)) (by simp only [Nat.sub_self, zero_add])
  exact (c1.seq (c2)).mono (by simp only [ev, RM.LE.steps]; omega) le_rfl

/-- One bit of the decoding. -/
def bDecBody : LS NBB :=
  .seq (.assign (KX 15) (emod (ev (KX 5)) (ec 2))) (.seq (.assign (KX 16) (emul (ev (KX 15)) (elt (ev (KX 6)) (ev (KX 1))))) (.seq (.assign (KX 3) (eadd (ev (KX 3)) (emul (ev (KX 16)) (emul (ev (KX 6)) (ev (KX 8)))))) (.seq (.assign (KX 7) (eadd (ev (KX 7)) (ev (KX 16)))) (.seq (.assign (KX 8) (emul (ev (KX 8)) (eadd (ec 1) (emul (ev (KX 16)) (esub (ev (KX 0)) (ec 1)))))) (.seq (.assign (KX 6) (eadd (ev (KX 6)) (esub (ec 1) (ev (KX 15))))) (.seq (.assign (KX 5) (ediv (ev (KX 5)) (ec 2))) (.seq (.assign (KX 15) (ec 0)) (.assign (KX 16) (ec 0)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bDecBody {V B km c : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ} {q : ℕ} (hq : q < 2 * km)
    (hB : 1 ≤ B) (hkmB : km ≤ B) (hBV : B ≤ V) (hV : B ^ (2 * km) ≤ V) (hc : c ≤ V) (hkm2 : 2 * km ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run bDecBody
      (bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ (q + 1)) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      600 (Nat.size V) := by
  have hkmV : km ≤ V := hkmB.trans hBV
  have he0 : decLen km c q ≤ 2 * km := (decLen_le km c q).trans (by omega)
  have he1 : B ^ decLen km c q ≤ V := (Nat.pow_le_pow_right hB he0).trans hV
  have he2 : decW B km c q ≤ V := (decW_lt hkmB hB c q).le.trans he1
  have he3 : decLen km c q ≤ V := he0.trans hkm2
  have he4 : BaseCount.zc q c ≤ V := (bzc_le q c).trans (by have := he3; have := decLen_le km c q; omega)
  have he5 : c / 2 ^ q ≤ V := (Nat.div_le_self _ _).trans hc
  have hkmV : km ≤ V := hkmB.trans hBV
  have hd0 : decLen km c (q + 1) ≤ 2 * km := (decLen_le km c (q + 1)).trans (by omega)
  have hd1 : B ^ decLen km c (q + 1) ≤ V := (Nat.pow_le_pow_right hB hd0).trans hV
  have hd2 : decW B km c (q + 1) ≤ V := (decW_lt hkmB hB c (q + 1)).le.trans hd1
  have hd3 : decLen km c (q + 1) ≤ V := hd0.trans hkm2
  have hd4 : BaseCount.zc (q + 1) c ≤ V := (bzc_le (q + 1) c).trans (by have := hd3; have := decLen_le km c (q + 1); omega)
  have hd5 : c / 2 ^ (q + 1) ≤ V := (Nat.div_le_self _ _).trans hc
  have hb1 : c / 2 ^ q % 2 ≤ V := (bit_le_one c q).trans (by omega)
  have hb2 : c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat ≤ V := by
    have := bit_le_one c q; have := Bool.toNat_le (decide (BaseCount.zc q c < km)); nlinarith
  have c1 := (LS.Run.assign (a := NBB) (KX 15) (emod (ev (KX 5)) (ec 2)) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 16) (emul (ev (KX 15)) (elt (ev (KX 6)) (ev (KX 1)))) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (KX 3) (eadd (ev (KX 3)) (emul (ev (KX 16)) (emul (ev (KX 6)) (ev (KX 8))))) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [decW_succ] <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (KX 7) (eadd (ev (KX 7)) (ev (KX 16))) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c (q + 1)) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [decLen_succ] <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (KX 8) (emul (ev (KX 8)) (eadd (ec 1) (emul (ev (KX 16)) (esub (ev (KX 0)) (ec 1))))) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c (q + 1)) (B ^ decLen km c q) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [pow_decLen_succ hB] <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (KX 6) (eadd (ev (KX 6)) (esub (ec 1) (ev (KX 15)))) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [bzc_succ'] <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 5) (ediv (ev (KX 5)) (ec 2)) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ q) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ (q + 1)) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [div_pow_succ'] <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 15) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ (q + 1)) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 (c / 2 ^ q % 2) (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ (q + 1)) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 0 (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (KX 16) (ec 0) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ (q + 1)) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 0 (c / 2 ^ q % 2 * (decide (BaseCount.zc q c < km)).toNat) 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (q + 1)) 0 (c / 2 ^ (q + 1)) (BaseCount.zc (q + 1) c) (decLen km c (q + 1)) (B ^ decLen km c (q + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9))))))))).mono (by omega) le_rfl

/-- **Decoding a code** by a scan over `2 km` bits. -/
def bDecL : LS NBB :=
  .seq (.assign (KX 8) (ec 1)) (.rep (emul (ec 2) (ev (KX 1))) bDecBody)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_bDecL {V B km c : ℕ} {t : Fin 14 → ℕ} {g : Fin GN → ℕ} {a : Fin 12 → ℕ}
    (hB : 1 ≤ B) (hkmB : km ≤ B) (hBV : B ≤ V) (hV : B ^ (2 * km) ≤ V) (hc : c ≤ V) (hkm2 : 2 * km ≤ V)
    (ht : msz t ≤ Nat.size V) (hg : msz g ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run bDecL
      (bstate t g a (kS B km 0 0 0 c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t g a (kS B km 0 (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (2 * km * (600 + 6) + 100) (Nat.size V) := by
  have hkmV : km ≤ V := hkmB.trans hBV
  have c1 := (LS.Run.assign (a := NBB) (KX 8) (ec 1) (W := Nat.size V)
    (σ := bstate t g a (kS B km 0 0 0 c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 0 0 c 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.rep (n := emul (ec 2) (ev (KX 1))) (s := bDecBody) (σ := bstate t g a (kS B km 0 0 0 c 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := 2 * km)
    (fun q => bstate t g a (kS B km 0 (decW B km c q) 0 (c / 2 ^ q) (BaseCount.zc q c) (decLen km c q) (B ^ decLen km c q) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [decW, decLen, decList, List.length_nil, arr, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.div_one, BaseCount.zc]) (by bsimp) (fun j hj => run_bDecBody hj hB hkmB hBV hV hc hkm2 ht hg ha) (by btac)).congr_out
    (σ'' := bstate t g a (kS B km 0 (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) rfl
  exact (c1.seq (c2)).mono (by simp only [ev, ec, emul, RM.LE.steps]; omega) le_rfl

end

end FullParams

end RegularSampling
