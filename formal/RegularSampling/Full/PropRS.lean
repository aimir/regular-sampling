/-
  The proposal machine: the conditional-Bernoulli loop on a node.

  Body registers (of the layout `7 + 64` of `CbLoopRS`): `0 n, 1 d, 2 E = encE, 3 A = encA, 4 u` (the exposed vertex),
  `5 t, 6 k, 7 S = encE` of the chosen set, `8` the loop flag, `9 L` (the number of candidates), `10` the wrapper's
  scratch register, `11` a scratch register for the adder's sign part, and `13–63` the HL programs' registers.
  The coin's approximation program is `cbProg` (HL), the adder `addP` (HL), both through `hlWrap`.
-/
import RegularSampling.Full.PropGlue
import RegularSampling.Machine.RM.HLAdd
import RegularSampling.Machine.RM.HLCoinCost

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Set codes -/

theorem encE_insert {n : ℕ} (S : Finset (Fin n)) (a : Fin n) (ha : a ∉ S) :
    encE (insert a S) = encE S + 2 ^ (a : ℕ) := by
  unfold encE
  have hm : (a : ℕ) ∈ Finset.range n := Finset.mem_range.2 a.2
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
  have h1 : ∀ i ∈ (Finset.range n).erase (a : ℕ),
      (decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ insert a S)).toNat * 2 ^ i =
        (decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ S)).toNat * 2 ^ i := by
    intro i hi
    have hia : i ≠ (a : ℕ) := Finset.ne_of_mem_erase hi
    congr 3
    apply propext
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨h, ?_⟩
      rcases Finset.mem_insert.1 hm with he | he
      · exact absurd (congrArg Fin.val he) hia
      · exact he
    · rintro ⟨h, hm⟩; exact ⟨h, Finset.mem_insert_of_mem hm⟩
  rw [Finset.sum_congr rfl h1]
  have h2 : (decide (∃ h : (a : ℕ) < n, (⟨a, h⟩ : Fin n) ∈ insert a S)).toNat = 1 := by
    simp
  have h3 : (decide (∃ h : (a : ℕ) < n, (⟨a, h⟩ : Fin n) ∈ S)).toNat = 0 := by
    simp [ha]
  rw [h2, h3]
  ring

/-! ### Initial HL states -/

theorem good_initSt {a b n O L : ℕ} (inp : Fin a → Option (Fin n)) (τ : Fin n → ℕ) (h : 2 ^ msz τ ≤ O) :
    HL.Good O L (HL.initSt (b := b) inp τ) := by
  have hv : ∀ x, HL.srcV inp τ x < O := by
    intro x
    unfold HL.srcV
    cases inp x with
    | none => exact lt_of_lt_of_le (Nat.one_le_two_pow) h
    | some r =>
      exact lt_of_lt_of_le ((Nat.lt_size_self (τ r)).trans_le (Nat.pow_le_pow_right (by norm_num) (size_le_msz τ r))) h
  refine ⟨fun x => ?_, fun _ _ => ?_, fun _ _ _ => rfl⟩
  · show |((HL.srcV inp τ x : ℕ) : ℤ)| < O
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hv x
  · show |(0 : ℤ)| < O
    have := lt_of_lt_of_le (Nat.one_le_two_pow (n := msz τ)) h
    simp; omega

/-! ### The layout -/

/-- The HL programs' registers. -/
def eσ : Fin 51 → Fin 64 := fun i => ⟨13 + i, by omega⟩

theorem eσ_inj : Function.Injective eσ := fun x y h => Fin.ext (by
  have := congrArg Fin.val h; simp only [eσ] at this; omega)

theorem PR_eσ_ne {i : Fin 51} {r : Fin 64} (hr : (r : ℕ) < 13) : PR (eσ i) ≠ PR r := fun h => by
  have := congrArg Fin.val h; simp [eσ, PR] at this; omega

theorem PR_eσ_ne_vA (i : Fin 51) (r : Fin 7) : PR (eσ i) ≠ vA 64 r := HL.natAdd_ne_vA _ _

theorem stP_upd7 (σ₀ : Fin 64 → ℕ) (t k s f s' : ℕ) : Function.update (stP σ₀ t k s f) 7 s' = stP σ₀ t k s' f := by
  funext i; simp only [stP, Function.update_apply]; split_ifs <;> simp_all

/-- The base registers at a node. -/
def propB (n d E A u L : ℕ) : Fin 64 → ℕ := fun i =>
  if i = 0 then n else if i = 1 then d else if i = 2 then E else if i = 3 then A else if i = 4 then u else
  if i = 9 then L else 0

theorem propB_high (n d E A u L : ℕ) {i : Fin 64} (hi : 10 ≤ (i : ℕ)) : propB n d E A u L i = 0 := by
  have h0 : i ≠ 0 := fun h => by subst h; simp at hi
  have h1 : i ≠ 1 := fun h => by subst h; simp at hi
  have h2 : i ≠ 2 := fun h => by subst h; simp at hi
  have h3 : i ≠ 3 := fun h => by subst h; simp at hi
  have h4 : i ≠ 4 := fun h => by subst h; simp at hi
  have h9 : i ≠ 9 := fun h => by subst h; simp at hi
  simp [propB, h0, h1, h2, h3, h4, h9]

theorem stP_high (σ₀ : Fin 64 → ℕ) (t k s f : ℕ) {i : Fin 64} (hi : 9 ≤ (i : ℕ)) : stP σ₀ t k s f i = σ₀ i := by
  have h5 : i ≠ 5 := fun h => by subst h; simp at hi
  have h6 : i ≠ 6 := fun h => by subst h; simp at hi
  have h7 : i ≠ 7 := fun h => by subst h; simp at hi
  have h8 : i ≠ 8 := fun h => by subst h; simp at hi
  simp [stP, Function.update_apply, h5, h6, h7, h8]

/-- Inputs of the coin program: the node, `t`, `k`, and `j` from the coin. -/
def inpC : Fin 40 → Option (Fin (7 + 64)) := fun x =>
  if x = 32 then some (PR 0) else if x = 33 then some (PR 1) else if x = 34 then some (PR 2) else
  if x = 35 then some (PR 3) else if x = 36 then some (PR 4) else if x = 25 then some (PR 5) else
  if x = 26 then some (PR 6) else if x = 37 then some (vA 64 0) else none

/-- Inputs of the adder: the node, `t`, and the set code. -/
def inpA : Fin 40 → Option (Fin (7 + 64)) := fun x =>
  if x = 32 then some (PR 0) else if x = 33 then some (PR 1) else if x = 34 then some (PR 2) else
  if x = 35 then some (PR 3) else if x = 36 then some (PR 4) else if x = 25 then some (PR 5) else
  if x = 10 then some (PR 7) else none

theorem inpC_ok : ∀ x r, inpC x = some r → (∀ i, Fin.natAdd 7 (eσ i) ≠ r) ∧ r ≠ Fin.natAdd 7 10 := by
  intro x r h
  unfold inpC at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first
    | exact ⟨fun i => PR_eσ_ne (by decide), by decide⟩
    | exact ⟨fun i => PR_eσ_ne_vA i 0, by decide⟩

theorem inpA_ok : ∀ x r, inpA x = some r → (∀ i, Fin.natAdd 7 (eσ i) ≠ r) ∧ r ≠ Fin.natAdd 7 10 := by
  intro x r h
  unfold inpA at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨fun i => PR_eσ_ne (by decide), by decide⟩

/-! ### Register sizes at a node -/

theorem size_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) : Nat.size x ≤ k := Nat.size_le.2 h

theorem size_le_self'' (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

theorem msz_propB {n d E A u L : ℕ} (hd : d ≤ n) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hu : u ≤ n) (hL : L ≤ n) :
    msz (propB n d E A u L) ≤ n * n + n := by
  refine RM.msz_le_of _ _ fun i => ?_
  unfold propB
  have h1 := size_le_self'' n
  have h2 := (size_le_self'' d).trans hd
  have h3 := size_le_of_lt_pow hE
  have h4 := size_le_of_lt_pow hA
  have h5 := (size_le_self'' u).trans hu
  have h6 := (size_le_self'' L).trans hL
  split_ifs <;> first | omega | simp

theorem msz_node {n d E A u L : ℕ} (hd : d ≤ n) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hu : u ≤ n) (hL : L ≤ n)
    (hn : 1 ≤ n) (r : Fin 7 → ℕ) (hr : ∀ i, r i ≤ 1) {t k s f : ℕ} (ht : t ≤ n) (hk : k ≤ n) (hs : s < 2 ^ n)
    (hf : f ≤ 1) : msz (Fin.append r (stP (propB n d E A u L) t k s f)) ≤ n * n + n :=
  msz_st r hr _ t k s f (msz_propB hd hE hA hu hL) ((size_le_self'' t).trans (by nlinarith))
    ((size_le_self'' k).trans (by nlinarith)) ((size_le_of_lt_pow hs).trans (by nlinarith)) hf (by nlinarith)

/-! ### The adder on the machine -/

/-- `κ = n² + n + 2`. -/
def KxA : RM.LE (7 + 64) := .bin .add (.bin .add (.bin .mul (.var (PR 0)) (.var (PR 0))) (.var (PR 0))) (.const 2)

def κA (n : ℕ) : ℕ := n * n + n + 2

/-- **The adder on the machine.** -/
def addLS : LS (7 + 64) := HL.hlWrap (fun i => PR (eσ i)) inpA (PR 10) KxA HL.addP 11 (PR 7) (PR 11)

/-- The adder's operation count and bit bound. -/
def SA (n : ℕ) : ℕ := KxA.steps + 12 * κA n + HL.addS (n + 1) n + 9 * 51 + 40
def WA (n : ℕ) : ℕ := max (n * n + n) (Nat.size (HL.VB (2 ^ κA n) (n + 1)))

theorem embR_inj : Function.Injective (fun i : Fin 51 => PR (eσ i)) := fun x y h =>
  eσ_inj (Fin.natAdd_injective _ _ h)

theorem srcV_some {a n : ℕ} {inp : Fin a → Option (Fin n)} {x : Fin a} {r : Fin n} (h : inp x = some r)
    (τ : Fin n → ℕ) : HL.srcV inp τ x = τ r := by
  unfold HL.srcV; rw [h]

theorem candV_eq {n d : ℕ} (v : RegNode n) (u : Fin n) {t : ℕ} {a : Fin n} {rest : List (Fin n)}
    (hdrop : ((v.cands d u).sort (· ≤ ·)).drop t = a :: rest) :
    HL.candV n d (encE v.E) (encA v.A) u t = (a : ℕ) := by
  have hl := (drop_cons_facts hdrop).1
  have hcl : t < (HL.clF n d (encE v.E) (encA v.A) u).length := by
    rw [clF_length_enc, ← Finset.length_sort (· ≤ ·)]; omega
  have hcl' : t < (HL.clL n d (encE v.E) (encA v.A) u).length := by rwa [← HL.clF_length]
  unfold HL.candV HL.candP
  rw [List.getD_eq_getElem _ _ hcl', ← HL.clF_get _ _ _ _ _ _ hcl]
  show HL.resR (encE v.E) n _ = _
  rw [← pv_val]
  have hmap := clF_map v d u
  have h1 : ((v.cands d u).sort (· ≤ ·))[t]'(by omega) = a := by
    have := congrArg (fun l => l[0]?) hdrop
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  rw [← h1]
  congr 1
  simp only [← hmap, List.getElem_map]

/-- **The adder's run** at a loop state with heads at the `t`-th candidate `a`. -/
theorem addLS_run {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n)
    {t k : ℕ} {a : Fin n} {rest : List (Fin n)} {S : Finset (Fin n)}
    (hdrop : ((v.cands d u).sort (· ≤ ·)).drop t = a :: rest)
    (hS : S ⊆ (((v.cands d u).sort (· ≤ ·)).take t).toFinset) (hk : k ≤ n) :
    LS.Run addLS
      (Fin.append (cr 0 0 0 1 0 0 0) (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) t k (encE S) 1))
      (Fin.append (cr 0 0 0 1 0 0 0)
        (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) t k (encE (insert a S)) 1))
      (SA n) (WA n) := by
  set l₀ := (v.cands d u).sort (· ≤ ·) with hl₀
  set L := (v.cands d u).card with hLd
  set σ₀ := propB n d (encE v.E) (encA v.A) u L with hσ₀
  set τ := Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k (encE S) 1) with hτ
  have hlen := (drop_cons_facts hdrop).1
  have hLl : l₀.length = L := Finset.length_sort _
  have hLn : L ≤ n := (Finset.card_le_univ _).trans (by simp)
  have haS : a ∉ S := fun h => not_mem_take_of_drop (Finset.sort_nodup _ _) hdrop (List.mem_toFinset.1 (hS h))
  have hcl : t < (HL.clL n d (encE v.E) (encA v.A) u).length := by
    rw [← HL.clF_length, clF_length_enc]; omega
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hSl := encE_lt S
  have hu : (u : ℕ) < n := u.2
  have hκ : n * n + n ≤ κA n := by unfold κA; omega
  have hpow : ∀ x, x ≤ n * n + n → 2 ^ x ≤ 2 ^ κA n := fun x hx => Nat.pow_le_pow_right (by norm_num) (hx.trans hκ)
  have h2n : 2 ^ n ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hnn : n < 2 ^ n := Nat.lt_two_pow_self
  have c1 : ∀ i, cr 0 0 0 1 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by omega)
  have hmτ : msz τ ≤ n * n + n := msz_node hd hE hA hu.le hLn hn _ c1 (by omega) hk hSl le_rfl
  -- the triple
  have hκ2 : 2 ^ (n + 1) ≤ 2 ^ κA n := Nat.pow_le_pow_right (by norm_num) (by unfold κA; nlinarith)
  have B : HL.AddOK n d (encE v.E) (encA v.A) u t (encE S) (2 ^ κA n) (n + 1) :=
    ⟨⟨by have := hpow n (by nlinarith); omega, by have := hpow (n * n) (by omega); omega,
      by have := hpow n (by nlinarith); have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); omega,
      by have := hpow n (by nlinarith); omega,
      by have : n + 3 ≤ 2 ^ (n + 1) := by
           have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega
         omega,
      by have := hpow n (by nlinarith); omega, by omega⟩, hcl,
      by rw [pow_succ] at hκ2; omega⟩
  have hT := HL.addP_HT B
  -- the run of the wrapper
  have hz : ∀ i, τ (PR (eσ i)) = 0 := fun i => by
    rw [hτ, Fin.append_right, stP_high _ _ _ _ _ (by show 9 ≤ 13 + (i : ℕ); omega), hσ₀,
      propB_high _ _ _ _ _ _ (by show 10 ≤ 13 + (i : ℕ); omega)]
  have hτT : τ (PR 10) = 0 := by
    rw [hτ, Fin.append_right, stP_high _ _ _ _ _ (by decide), hσ₀, propB_high _ _ _ _ _ _ (by decide)]
  have hst : ∀ i : Fin 64, (i : ℕ) < 5 → τ (PR i) = σ₀ i := fun i hi => by
    rw [hτ, Fin.append_right]
    have h5 : i ≠ 5 := fun h => by subst h; simp at hi
    have h6 : i ≠ 6 := fun h => by subst h; simp at hi
    have h7 : i ≠ 7 := fun h => by subst h; simp at hi
    have h8 : i ≠ 8 := fun h => by subst h; simp at hi
    simp [stP, Function.update_apply, h5, h6, h7, h8]
  have hτ0 : τ (PR 0) = n := by rw [hst 0 (by decide)]; rfl
  have hK : KxA.eval (Function.update τ (PR 10) 1) = κA n := by
    simp only [KxA, RM.LE.eval, BOp.f, Function.update_of_ne (show PR 0 ≠ PR 10 by decide), hτ0, κA]
  have hg := good_initSt (b := 6) (L := n + 1) inpA τ (hpow _ hmτ)
  have hpre : HL.PIn n d (encE v.E) (encA v.A) u (HL.initSt inpA τ) ∧ (HL.initSt (b := 6) inpA τ).s 25 = t ∧
      (HL.initSt (b := 6) inpA τ).s 10 = encE S := by
    have v32 : HL.srcV inpA τ 32 = n := by rw [srcV_some (inp := inpA) (x := 32) (r := PR 0) rfl τ, hτ0]
    have v33 : HL.srcV inpA τ 33 = d := by rw [srcV_some (inp := inpA) (x := 33) (r := PR 1) rfl τ, hst 1 (by decide)]; rfl
    have v34 : HL.srcV inpA τ 34 = encE v.E := by rw [srcV_some (inp := inpA) (x := 34) (r := PR 2) rfl τ, hst 2 (by decide)]; rfl
    have v35 : HL.srcV inpA τ 35 = encA v.A := by rw [srcV_some (inp := inpA) (x := 35) (r := PR 3) rfl τ, hst 3 (by decide)]; rfl
    have v36 : HL.srcV inpA τ 36 = u := by rw [srcV_some (inp := inpA) (x := 36) (r := PR 4) rfl τ, hst 4 (by decide)]; rfl
    have v25 : HL.srcV inpA τ 25 = t := by rw [srcV_some (inp := inpA) (x := 25) (r := PR 5) rfl τ, hτ, Fin.append_right]; simp
    have v10 : HL.srcV inpA τ 10 = encE S := by rw [srcV_some (inp := inpA) (x := 10) (r := PR 7) rfl τ, hτ, Fin.append_right]; simp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [HL.initSt]
    · rw [v32]
    · rw [v33]
    · rw [v34]
    · rw [v35]
    · rw [v36]
    · rw [v25]
    · rw [v10]
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ κA n) (L := n + 1) (fun i => PR (eσ i)) embR_inj inpA (PR 10) KxA
    HL.addP 11 (PR 7) (PR 11) (fun i => PR_eσ_ne (by decide)) (fun i => PR_eσ_ne (by decide))
    (fun i => PR_eσ_ne (by decide)) (by decide) (by decide) (by decide) inpA_ok τ hz hτT hK rfl hT hg hpre
  rw [hpost, candV_eq v u hdrop] at hrun
  have e1 : (((encE S : ℕ) : ℤ) + 2 ^ (a : ℕ)).toNat = encE (insert a S) := by
    rw [encE_insert S a haS, show ((encE S : ℕ) : ℤ) + 2 ^ (a : ℕ) = ((encE S + 2 ^ (a : ℕ) : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  have e2 : (-(((encE S : ℕ) : ℤ) + 2 ^ (a : ℕ))).toNat = 0 := by
    have : (0 : ℤ) ≤ ((encE S : ℕ) : ℤ) + 2 ^ (a : ℕ) := by positivity
    omega
  rw [e1, e2, hτ, append_update_PR, append_update_PR, stP_upd7,
    Function.update_eq_self_iff.2 (by rw [stP_high _ _ _ _ _ (by decide), hσ₀, propB_high _ _ _ _ _ _ (by decide)])]
    at hrun
  refine hrun.mono (by unfold SA; norm_num) (max_le_max hmτ le_rfl)

/-! ### The coin values as approximations -/

theorem cbA_le {m : ℕ} (x : Fin m → ℕ) (a : Fin m) (rest : List (Fin m)) (k j : ℕ) (hk : 1 ≤ k) :
    Num.cbA x a rest k j ≤ 2 ^ j := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold Num.cbA
  set X := x a * ((rest : Multiset (Fin m)).map x).esymm (k' + 1 - 1) with hX
  set D := (((a :: rest : List (Fin m)) : Multiset (Fin m)).map x).esymm (k' + 1) with hD
  have hXD : X ≤ D := by
    rw [hX, hD, ← Multiset.cons_coe, Multiset.map_cons, Num.esymm_cons, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _
  rcases Nat.eq_zero_or_pos D with h0 | hpos
  · rw [h0, mul_zero, Nat.div_zero]; exact Nat.zero_le _
  · apply Nat.lt_succ_iff.1
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := Nat.mul_le_mul_left (2 ^ (j + 1)) hXD
    rw [pow_succ] at this ⊢
    nlinarith

/-- The coin approximations: the values of `cbProg`, at the `t`-th candidate with `k ≥ 1` to choose. -/
def Acoin (c₀ n d E A u : ℕ) (t k j : ℕ) : ℤ :=
  if h : t < (HL.clF n d E A u).length ∧ 1 ≤ k then (HL.coinVal c₀ n d E A u t k j h.1 : ℤ) else 0

theorem Acoin_size (c₀ n d E A u t k j : ℕ) : Nat.size (Acoin c₀ n d E A u t k j).natAbs ≤ j + 1 := by
  unfold Acoin
  split_ifs with h
  · rw [Int.natAbs_natCast]
    exact Nat.size_le.2 ((cbA_le _ _ _ k j h.2).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  · simp

/-- `κ = 2^20 (n + 1) (j + n + c₀ + 8)²`, from `j` (coin register `0`) and `n` (body register `0`). -/
def KxK (c₀ : ℕ) : RM.LE (7 + 64) := .bin .add (.bin .add (.var (vA 64 0)) (.var (PR 0))) (.const (c₀ + 8))

def KxC (c₀ : ℕ) : RM.LE (7 + 64) :=
  .bin .mul (.bin .mul (.const (2 ^ 20)) (.bin .add (.var (PR 0)) (.const 1))) (.bin .mul (KxK c₀) (KxK c₀))

/-- **The coin's approximation program**: `cbProg` through the wrapper. -/
def apxC (c₀ : ℕ) : RS (7 + 64) :=
  .det (HL.hlWrap (fun i => PR (eσ i)) inpC (PR 10) (KxC c₀) (HL.cbProg c₀) 37 (vA 64 4) (vA 64 5))

/-- The per-round cost bound the coin's approximation program needs. -/
def CoinCost (kk b₀ c₀ n d E A u c e : ℕ) (Ka : ℝ≥0∞) : Prop :=
  ∀ j k, 1 ≤ k → k ≤ n →
    (detK kk b₀ ((KxC c₀).steps + 12 * HL.coinκ c₀ n j + HL.coinS c₀ n d E A u k j (n + 1) + 9 * 51 + 40)
      (max (max (j + 1) (n * n + n)) (Nat.size (HL.VB (2 ^ HL.coinκ c₀ n j) (n + 1))))
      (max 3 (max (KxC c₀).mc (HL.cbProg c₀).cmx)) (max 30 (KxC c₀).nn) : ℝ≥0∞) ≤ Ka * ((c * (c + j + 1) ^ e : ℕ) + 1)

set_option maxHeartbeats 1000000 in
/-- **The coin's approximation program** at a loop state with `k ≥ 1` to choose at the `t`-th candidate. -/
theorem apxC_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {c₀ kk b₀ c e : ℕ}
    {Ka : ℝ≥0∞} (hKa : CoinCost kk b₀ c₀ n d (encE v.E) (encA v.A) u c e Ka)
    {t k : ℕ} {a : Fin n} {rest : List (Fin n)} {S : Finset (Fin n)}
    (hdrop : ((v.cands d u).sort (· ≤ ·)).drop t = a :: rest) (hk : 0 < k) (hkr : k ≤ rest.length + 1)
    (hS : S ⊆ (((v.cands d u).sort (· ≤ ·)).take t).toFinset) (j uu : ℕ) (huu : uu < 2 ^ j) :
    Impl ((apxC c₀).den kk b₀
        (apE (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) t k (encE S) 1) (j, uu)))
      (Rand.work c (c + j))
      (fun _ => apA (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) t k (encE S) 1)
        (Acoin c₀ n d (encE v.E) (encA v.A) u t k) j uu) Ka e := by
  set L := (v.cands d u).card with hLd
  set σ₀ := propB n d (encE v.E) (encA v.A) u L with hσ₀
  set σ := stP σ₀ t k (encE S) 1 with hσ
  have hlen := (drop_cons_facts hdrop).1
  have hLl : ((v.cands d u).sort (· ≤ ·)).length = L := Finset.length_sort _
  have hLn : L ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hcl : t < (HL.clF n d (encE v.E) (encA v.A) u).length := by rw [clF_length_enc]; omega
  have hkc : k ≤ (HL.clF n d (encE v.E) (encA v.A) u).length - t := by rw [clF_length_enc]; omega
  have hkn : k ≤ n := by omega
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hSl := encE_lt S
  have hu : (u : ℕ) < n := u.2
  have hmσ : msz σ ≤ n * n + n :=
    msz_stP σ₀ t k (encE S) 1 (msz_propB hd hE hA hu.le hLn) ((size_le_self'' t).trans (by nlinarith))
      ((size_le_self'' k).trans (by nlinarith)) ((size_le_of_lt_pow hSl).trans (by nlinarith))
      (by rw [Nat.size_one]; nlinarith)
  have hB := HL.coinOK c₀ n d (encE v.E) (encA v.A) u t k j hn hd hE hA hu hcl hk hkc
  have hT := HL.cbProg_HT hB
  -- values of the coin state
  have hσ0 : σ 0 = n := by simp [hσ, stP, hσ₀, propB]
  have hz : ∀ i, σ (eσ i) = 0 := fun i => by
    rw [hσ, stP_high _ _ _ _ _ (by show 9 ≤ 13 + (i : ℕ); omega), hσ₀,
      propB_high _ _ _ _ _ _ (by show 10 ≤ 13 + (i : ℕ); omega)]
  have hσT : σ 10 = 0 := by rw [hσ, stP_high _ _ _ _ _ (by decide), hσ₀, propB_high _ _ _ _ _ _ (by decide)]
  have hK : (KxC c₀).eval (Function.update (apE σ (j, uu)) (Fin.natAdd 7 10) 1) = HL.coinκ c₀ n j := by
    have e1 : Function.update (apE σ (j, uu)) (Fin.natAdd 7 10) 1 (vA 64 0) = j := by
      rw [Function.update_of_ne (HL.natAdd_ne_vA _ _).symm, HL.apE_vA0]
    have e2 : Function.update (apE σ (j, uu)) (Fin.natAdd 7 10) 1 (PR 0) = n := by
      rw [Function.update_of_ne (show PR 0 ≠ Fin.natAdd 7 10 by decide), HL.apE_natAdd, hσ0]
    simp only [KxC, KxK, RM.LE.eval, BOp.f, e1, e2, HL.coinκ, HL.coinK]
    ring
  have hκ : max (j + 1) (n * n + n) ≤ HL.coinκ c₀ n j := by
    unfold HL.coinκ HL.coinK
    have h1 : j + n + c₀ + 8 ≤ (j + n + c₀ + 8) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 2 ^ 20 := Nat.one_le_two_pow
    refine max_le ?_ ?_ <;> nlinarith
  have hg := good_initSt (b := 6) (L := n + 1) inpC (apE σ (j, uu))
    (Nat.pow_le_pow_right (by norm_num) ((HL.msz_apE σ huu).trans ((max_le_max le_rfl hmσ).trans hκ)))
  have hsrc : ∀ (x : Fin 40) (r : Fin 64), inpC x = some (PR r) → HL.srcV inpC (apE σ (j, uu)) x = σ r :=
    fun x r h => by rw [srcV_some h, HL.apE_natAdd]
  have hpre : HL.CoinIn n d (encE v.E) (encA v.A) u t k j (HL.initSt inpC (apE σ (j, uu))) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [HL.initSt]
    · rw [hsrc 32 0 rfl, hσ0]
    · rw [hsrc 33 1 rfl]; simp [hσ, stP, hσ₀, propB]
    · rw [hsrc 34 2 rfl]; simp [hσ, stP, hσ₀, propB]
    · rw [hsrc 35 3 rfl]; simp [hσ, stP, hσ₀, propB]
    · rw [hsrc 36 4 rfl]; simp [hσ, stP, hσ₀, propB]
    · rw [hsrc 25 5 rfl]; simp [hσ]
    · rw [hsrc 26 6 rfl]; simp [hσ]
    · rw [srcV_some (inp := inpC) (x := 37) (r := vA 64 0) rfl, HL.apE_vA0]
  have hpost : ∀ τ' : HL.St 40 6, τ'.s 37 = HL.coinVal c₀ n d (encE v.E) (encA v.A) u t k j hB.ht →
      τ'.s 37 = Acoin c₀ n d (encE v.E) (encA v.A) u t k j := fun τ' h => by
    rw [h]; unfold Acoin; rw [dif_pos ⟨hcl, hk⟩]
  have hcostb : (detK kk b₀ ((KxC c₀).steps + 12 * HL.coinκ c₀ n j +
      HL.coinS c₀ n d (encE v.E) (encA v.A) u k j (n + 1) + 9 * (40 + 6 + 5) + 40)
      (max (max (j + 1) (msz σ)) (Nat.size (HL.VB (2 ^ HL.coinκ c₀ n j) (n + 1))))
      (max 3 (max (KxC c₀).mc (HL.cbProg c₀).cmx)) (max 30 (KxC c₀).nn) : ℝ≥0∞) ≤
        Ka * ((c * (c + j + 1) ^ e : ℕ) + 1) := by
    refine le_trans ?_ (hKa j k hk hkn)
    exact_mod_cast HL.detK_mono (k := kk) (b₀ := b₀) le_rfl (max_le_max (max_le_max le_rfl hmσ) le_rfl)
      le_rfl le_rfl
  have hT10 : ∀ i, eσ i ≠ 10 := fun i h => by
    have : (eσ i : ℕ) = 10 := congrArg Fin.val h
    simp only [eσ] at this; omega
  have key := HL.hlApx_impl (a := 40) (b' := 6) (ab := 64) kk b₀ eσ eσ_inj inpC 10 (KxC c₀) (HL.cbProg c₀) 37
    hT10 inpC_ok σ hz hσT (Acoin c₀ n d (encE v.E) (encA v.A) u t k) c j uu huu Ka e
    (O := 2 ^ HL.coinκ c₀ n j) (L := n + 1) (κ := HL.coinκ c₀ n j)
    (S := HL.coinS c₀ n d (encE v.E) (encA v.A) u k j (n + 1))
    (Pre := HL.CoinIn n d (encE v.E) (encA v.A) u t k j)
    (Post := fun τ' => τ'.s 37 = HL.coinVal c₀ n d (encE v.E) (encA v.A) u t k j hB.ht) hK rfl hT hg hpre hpost hcostb
  exact key

/-! ### The weighted conditional-Bernoulli loop at a node -/

/-- The adder's constant bound. -/
def CA : ℕ := max 3 (max KxA.mc HL.addP.cmx)

theorem addLS_mc : addLS.mc ≤ CA := HL.hlWrap_mc _ _ _ _ _ _ _ _

theorem size_WA (n : ℕ) : n * n + n ≤ WA n := le_max_left _ _

/-- **The loop's hypotheses at a node.** -/
theorem propCbHyp {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {kk b₀ c e : ℕ} (hc : 1 ≤ c)
    (he : 53 ≤ e) {Ka : ℝ≥0∞} (hKa : CoinCost kk b₀ c₀ n d (encE v.E) (encA v.A) u c e Ka) :
    CbHyp kk b₀ (apxC c₀) addLS ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) c
      (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) encE (WA n) (SA n) CA
      (Acoin c₀ n d (encE v.E) (encA v.A) u) Ka e := by
  have hLn : (v.cands d u).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hk₀ : v.resDeg d u ≤ n := (Nat.sub_le _ _).trans hd
  have hW := size_WA n
  have hu : (u : ℕ) < n := u.2
  refine ⟨hc, he, by simp [propB, Finset.length_sort], Finset.sort_nodup _ _, ?_, ?_, ?_, ?_, by nlinarith, addLS_mc,
    by unfold CA; omega, ?_, ?_, ?_, ?_⟩
  · exact (msz_propB hd (encE_lt _) (encA_lt _) hu.le hLn).trans hW
  · rw [Finset.length_sort]
    exact ((size_le_self'' _).trans (by omega : (v.cands d u).card + 1 ≤ n + 1)).trans (by nlinarith)
  · exact ((size_le_self'' _).trans hk₀).trans (by nlinarith)
  · intro S _; exact (size_le_of_lt_pow (encE_lt S)).trans (by nlinarith)
  · intro t a rest k hdrop hk hkr j
    have hlen := (drop_cons_facts hdrop).1
    have hcl : t < (HL.clF n d (encE v.E) (encA v.A) u).length := by
      rw [clF_length_enc, ← Finset.length_sort (· ≤ ·)]; omega
    have hkm : k ≤ v.m := by
      have : (v.cands d u).card ≤ v.m := by
        unfold RegNode.cands RegNode.m
        exact (Finset.card_filter_le _ _).trans (Finset.card_erase_le)
      rw [← Finset.length_sort (· ≤ ·)] at this; omega
    unfold Acoin
    rw [dif_pos ⟨hcl, hk⟩]
    exact coinVal_spec v d ht hm hC u t k j hdrop hk hkr hkm hcl
  · intro t k j; exact (Acoin_size _ _ _ _ _ _ t k j).trans (by omega)
  · intro t a rest k S hdrop hk hkr hS j uu huu
    exact apxC_impl v u hn hd hKa hdrop hk hkr hS j uu huu
  · intro t a rest k S hdrop _ hkk hS
    exact addLS_run v u hn hd hdrop hS (hkk.trans hk₀)

/-- **The weighted proposal loop implements the conditional-Bernoulli law with weights `e^{β*}`.** -/
theorem propCB_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {kk b₀ c e : ℕ} (hc : 1 ≤ c)
    (he : 53 ≤ e) {Ka : ℝ≥0∞} (hKa : CoinCost kk b₀ c₀ n d (encE v.E) (encA v.A) u c e Ka)
    (hne : (v.cands d u).Nonempty) :
    Impl ((cbLoopRS (apxC c₀) addLS).den kk b₀
        (cbE (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length encE
          ((v.cands d u).sort (· ≤ ·), v.resDeg d u, ∅)))
      (condBernoulli ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) c)
      (cbOut (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length
        (v.resDeg d u) encE) (KcbLoop Ka kk b₀ (WA n) (SA n) CA e addLS) e :=
  cbLoop_impl (propCbHyp v u hn hd ht hm hC hc he hKa) (decE n) decE_encE (by
    intro h
    have := congrArg List.length h
    rw [Finset.length_sort, List.length_nil] at this
    exact Finset.card_ne_zero.2 hne this)

/-! ### The coin's per-round cost is paid by the declared work -/

/-- The coin program's constant bit size and expression size. -/
def CcC (c₀ : ℕ) : ℕ := max 3 (max (KxC c₀).mc (HL.cbProg c₀).cmx)
def NnC (c₀ : ℕ) : ℕ := max 30 (KxC c₀).nn

theorem KxC_steps (c₀ : ℕ) : (KxC c₀).steps = 25 := by simp [KxC, KxK, RM.LE.steps]

theorem coinκ_le (c₀ n j : ℕ) : HL.coinκ c₀ n j ≤ 2 ^ 20 * HL.coinK c₀ n j ^ 3 := by
  unfold HL.coinκ
  have hnK : n + 1 ≤ HL.coinK c₀ n j := by unfold HL.coinK; omega
  calc 2 ^ 20 * (n + 1) * HL.coinK c₀ n j ^ 2 ≤ 2 ^ 20 * HL.coinK c₀ n j * HL.coinK c₀ n j ^ 2 := by gcongr
    _ = 2 ^ 20 * HL.coinK c₀ n j ^ 3 := by ring

theorem coinW_le (c₀ n j : ℕ) :
    max (max (j + 1) (n * n + n)) (Nat.size (HL.VB (2 ^ HL.coinκ c₀ n j) (n + 1))) ≤ 2 ^ 23 * HL.coinK c₀ n j ^ 4 := by
  set K := HL.coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold HL.coinK; omega
  have hnK : n + 2 ≤ K := by rw [hKd]; unfold HL.coinK; omega
  have hjK : j + 1 ≤ K := by rw [hKd]; unfold HL.coinK; omega
  have hVB : Nat.size (HL.VB (2 ^ HL.coinκ c₀ n j) (n + 1)) = (HL.coinκ c₀ n j + 2) * (n + 2) + 1 := by
    unfold HL.VB
    rw [show 4 * 2 ^ HL.coinκ c₀ n j = 2 ^ (HL.coinκ c₀ n j + 2) by rw [pow_add]; ring, ← pow_mul,
      Nat.size_pow]
  rw [hVB]
  set K4 := K ^ 4 with hK4d
  have hκ := coinκ_le c₀ n j
  rw [← hKd] at hκ
  have k1 : K ≤ K4 := by rw [hK4d]; exact Nat.le_self_pow (by norm_num) K
  have kk : n * n + n ≤ K4 := by
    have : n * n + n ≤ K * K := by nlinarith
    exact this.trans (by rw [hK4d, show K * K = K ^ 2 by ring]; exact Nat.pow_le_pow_right (by omega) (by norm_num))
  have e1 : (HL.coinκ c₀ n j + 2) * (n + 2) ≤ (2 ^ 20 * K ^ 3 + 2) * K := Nat.mul_le_mul (by omega) hnK
  have e2 : (2 ^ 20 * K ^ 3 + 2) * K = 2 ^ 20 * K4 + 2 * K := by rw [hK4d]; ring
  refine max_le (max_le (by omega) (by omega)) (by omega)

/-- The coin's per-round constant. -/
def KaC (kk b₀ c₀ n : ℕ) : ℕ :=
  2 ^ 65 * 81 ^ c₀ * opc kk 0 * ((b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) ^ 53 * (n + c₀ + 8) ^ 224

theorem assoc_K (a b c d K : ℕ) : (a * (b * K ^ 12)) * (c * (d * K ^ 212)) = a * b * c * d * K ^ 224 := by ring

theorem assoc_R (x q r : ℕ) : x * (q * r) = x * q * r := (mul_assoc _ _ _).symm

theorem max_succ_le (b Y : ℕ) : max b (max 1 Y) + 1 ≤ (b + 1) * (Y + 2) := by
  have h : max b (max 1 Y) + 1 ≤ b + (Y + 2) := by omega
  exact h.trans (by nlinarith)

set_option maxHeartbeats 1000000 in
/-- **The coin's per-round cost is paid by the declared work `c (c + j + 1)^e`**, for `e ≥ 224`. -/
theorem coinCost_holds (kk b₀ c₀ n d E A u c e : ℕ) (hc : 1 ≤ c) (he : 224 ≤ e) :
    CoinCost kk b₀ c₀ n d E A u c e (KaC kk b₀ c₀ n : ℝ≥0∞) := by
  intro j k _ hk
  set K := HL.coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold HL.coinK; omega
  set S := (KxC c₀).steps + 12 * HL.coinκ c₀ n j + HL.coinS c₀ n d E A u k j (n + 1) + 9 * 51 + 40 with hS
  set W := max (max (j + 1) (n * n + n)) (Nat.size (HL.VB (2 ^ HL.coinκ c₀ n j) (n + 1))) with hW
  -- the operation count
  have hSb : S ≤ 2 ^ 65 * (81 ^ c₀ * K ^ 12) := by
    have h1 := HL.coinS_poly c₀ n d E A u k j hk
    rw [← hKd, mul_assoc] at h1
    have hκ := coinκ_le c₀ n j
    rw [← hKd] at hκ
    have k3 : K ^ 3 ≤ K ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hb : K ^ 12 ≤ 81 ^ c₀ * K ^ 12 := Nat.le_mul_of_pos_left _ (by positivity)
    have h1' : 1 ≤ K ^ 12 := Nat.one_le_pow _ _ (by omega)
    rw [hS, KxC_steps]
    generalize 81 ^ c₀ * K ^ 12 = X at *
    generalize K ^ 12 = K12 at *
    generalize K ^ 3 = K3 at *
    omega
  -- the bit bound
  have hWb := coinW_le c₀ n j
  rw [← hW, ← hKd] at hWb
  set Y := max 30 (KxC c₀).nn * (W + max 3 (max (KxC c₀).mc (HL.cbProg c₀).cmx) + 1) + W with hY
  have hY2 : Y + 2 ≤ (NnC c₀ + 1) * (CcC c₀ + 3) * (2 ^ 24 * K ^ 4) := by
    have k4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ (by omega)
    show NnC c₀ * (W + CcC c₀ + 1) + W + 2 ≤ _
    have a1 : NnC c₀ * (W + CcC c₀ + 1) + W + 2 ≤ (NnC c₀ + 1) * (W + CcC c₀ + 3) := by nlinarith
    have a2 : W + CcC c₀ + 3 ≤ (CcC c₀ + 3) * (W + 1) := by nlinarith
    have a3 : W + 1 ≤ 2 ^ 24 * K ^ 4 := by omega
    calc NnC c₀ * (W + CcC c₀ + 1) + W + 2 ≤ (NnC c₀ + 1) * (W + CcC c₀ + 3) := a1
      _ ≤ (NnC c₀ + 1) * ((CcC c₀ + 3) * (W + 1)) := Nat.mul_le_mul_left _ a2
      _ ≤ (NnC c₀ + 1) * ((CcC c₀ + 3) * (2 ^ 24 * K ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a3)
      _ = _ := by ring
  set B := max b₀ (max 1 Y) with hB
  have hB1 : B + 1 ≤ (b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24 * K ^ 4 := by
    calc B + 1 ≤ (b₀ + 1) * (Y + 2) := max_succ_le b₀ Y
      _ ≤ (b₀ + 1) * ((NnC c₀ + 1) * (CcC c₀ + 3) * (2 ^ 24 * K ^ 4)) := Nat.mul_le_mul_left _ hY2
      _ = _ := by ring
  have hopc : opc kk B ≤ opc kk 0 * (B + 1) ^ 53 := opc_scale kk B
  have hpow : (B + 1) ^ 53 ≤ ((b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) ^ 53 * K ^ 212 := by
    calc (B + 1) ^ 53 ≤ ((b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24 * K ^ 4) ^ 53 := Nat.pow_le_pow_left hB1 _
      _ = _ := by rw [mul_pow, ← pow_mul]
  -- `K ≤ (j + 1)(n + c₀ + 8)` and `(j + 1)^224 ≤ c (c + j + 1)^e`
  have hKj : K ≤ (j + 1) * (n + c₀ + 8) := by
    rw [hKd]; unfold HL.coinK
    have : (j + 1) * (n + c₀ + 8) = j * (n + c₀ + 8) + (n + c₀ + 8) := by ring
    rw [this]
    have : j ≤ j * (n + c₀ + 8) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hje : (j + 1) ^ 224 ≤ c * (c + j + 1) ^ e :=
    (Nat.pow_le_pow_left (by omega) 224).trans ((Nat.pow_le_pow_right (by omega) he).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have hK224 : K ^ 224 ≤ (n + c₀ + 8) ^ 224 * (c * (c + j + 1) ^ e) := by
    calc K ^ 224 ≤ ((j + 1) * (n + c₀ + 8)) ^ 224 := Nat.pow_le_pow_left hKj _
      _ = (n + c₀ + 8) ^ 224 * (j + 1) ^ 224 := by rw [mul_pow, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hje
  have hdet : detK kk b₀ S W (max 3 (max (KxC c₀).mc (HL.cbProg c₀).cmx)) (max 30 (KxC c₀).nn) ≤
      KaC kk b₀ c₀ n * (c * (c + j + 1) ^ e) := by
    unfold detK
    rw [← hY, ← hB]
    calc S * opc kk B ≤ (2 ^ 65 * (81 ^ c₀ * K ^ 12)) *
          (opc kk 0 * (((b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) ^ 53 * K ^ 212)) :=
          Nat.mul_le_mul hSb (hopc.trans (Nat.mul_le_mul_left _ hpow))
      _ = 2 ^ 65 * 81 ^ c₀ * opc kk 0 * ((b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) ^ 53 * K ^ 224 :=
          assoc_K _ _ _ _ _
      _ ≤ 2 ^ 65 * 81 ^ c₀ * opc kk 0 * ((b₀ + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) ^ 53 *
          ((n + c₀ + 8) ^ 224 * (c * (c + j + 1) ^ e)) := Nat.mul_le_mul_left _ hK224
      _ = KaC kk b₀ c₀ n * (c * (c + j + 1) ^ e) := assoc_R _ _ _
  calc (detK kk b₀ S W (max 3 (max (KxC c₀).mc (HL.cbProg c₀).cmx)) (max 30 (KxC c₀).nn) : ℝ≥0∞)
      ≤ ((KaC kk b₀ c₀ n * (c * (c + j + 1) ^ e) : ℕ) : ℝ≥0∞) := by exact_mod_cast hdet
    _ ≤ (KaC kk b₀ c₀ n : ℝ≥0∞) * ((c * (c + j + 1) ^ e : ℕ) + 1) := by push_cast; gcongr; exact le_self_add

end

end FullParams

end RegularSampling
