/-
  The proposal machine, uniform branch: the conditional-Bernoulli loop with unit weights.

  * `cbX_ones`: with unit weights the bias at the head of `a :: rest` with `k` to choose is `k / (|rest| + 1)`;
  * `condBernoulli_ones_dist`: with unit weights the conditional-Bernoulli law is uniform on the `k`-subsets.
-/
import RegularSampling.Full.PropRS
import RegularSampling.Machine.RM.HLUni

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Unit weights -/

section Ones

variable {α : Type} [DecidableEq α]

theorem esymm_ones (l : List α) (k : ℕ) :
    ((l.map (fun _ => (1 : ℝ)) : List ℝ) : Multiset ℝ).esymm k = (l.length.choose k : ℝ) := by
  unfold Multiset.esymm
  have h1 : ∀ t ∈ Multiset.powersetCard k ((l.map (fun _ => (1 : ℝ)) : List ℝ) : Multiset ℝ), t.prod = 1 := by
    intro t ht
    have hle := (Multiset.mem_powersetCard.1 ht).1
    have : ∀ x ∈ t, x = (1 : ℝ) := fun x hx => by
      have := Multiset.mem_of_le hle hx
      simp only [Multiset.mem_coe, List.mem_map] at this
      obtain ⟨_, _, rfl⟩ := this; rfl
    rw [Multiset.eq_replicate_of_mem this, Multiset.prod_replicate, one_pow]
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard,
    Multiset.coe_card, List.length_map, nsmul_eq_mul, mul_one]

theorem cbX_ones (a : α) (rest : List α) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ rest.length + 1) :
    cbX (fun _ => (1 : ℝ)) a rest k = (k : ℝ) / (rest.length + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold cbX
  rw [esymm_ones, esymm_ones, List.length_cons, Nat.add_sub_cancel, one_mul]
  have hc := Nat.add_one_mul_choose_eq rest.length k'
  have hpos : (0 : ℝ) < ((rest.length + 1).choose (k' + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hr : (0 : ℝ) < (rest.length : ℝ) + 1 := by positivity
  rw [div_eq_div_iff hpos.ne' hr.ne']
  have : ((rest.length + 1 : ℕ) : ℝ) * (rest.length.choose k' : ℝ) =
      ((rest.length + 1).choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at this ⊢
  linarith

/-- **With unit weights the conditional-Bernoulli law is uniform on the `k`-subsets.** -/
theorem condBernoulli_ones_dist (l : List α) (hl : l.Nodup) (k : ℕ) (hk : k ≤ l.length) (c : ℕ) (S : Finset α) :
    (condBernoulli l (fun _ => (1 : ℝ)) k c).dist S = (uniform (l.toFinset.powersetCard k)).dist S := by
  have hne : (l.toFinset.powersetCard k).Nonempty := Finset.powersetCard_nonempty.2 (by
    rw [List.toFinset_card_of_nodup hl]; exact hk)
  rw [condBernoulli_dist l hl _ (fun _ => one_pos) k hk c S, uniform_dist _ hne]
  simp only [Finset.mem_powersetCard, Finset.card_powersetCard, List.toFinset_card_of_nodup hl]
  by_cases h : S ⊆ l.toFinset ∧ S.card = k
  · rw [if_pos h, if_pos h, Finset.prod_const_one, esymm_ones, one_div, ENNReal.ofReal_inv_of_pos (by
      exact_mod_cast Nat.choose_pos hk), ENNReal.ofReal_natCast]
  · rw [if_neg h, if_neg h]

end Ones

/-! ### The uniform branch's coin program -/

/-- `κ = j + n² + n + 2`. -/
def KxU : RM.LE (7 + 64) :=
  .bin .add (.bin .add (.bin .add (.var (vA 64 0)) (.bin .mul (.var (PR 0)) (.var (PR 0)))) (.var (PR 0))) (.const 2)

def κU (n j : ℕ) : ℕ := j + n * n + n + 2

/-- Inputs of the uniform coin program: `j`, `k`, `L`, `t`. -/
def inpU : Fin 40 → Option (Fin (7 + 64)) := fun x =>
  if x = 37 then some (vA 64 0) else if x = 26 then some (PR 6) else if x = 24 then some (PR 9) else
  if x = 25 then some (PR 5) else none

theorem inpU_ok : ∀ x r, inpU x = some r → (∀ i, Fin.natAdd 7 (eσ i) ≠ r) ∧ r ≠ Fin.natAdd 7 10 := by
  intro x r h
  unfold inpU at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first
    | exact ⟨fun i => PR_eσ_ne (by decide), by decide⟩
    | exact ⟨fun i => PR_eσ_ne_vA i 0, by decide⟩

/-- **The uniform branch's coin approximation program.** -/
def apxU : RS (7 + 64) := .det (HL.hlWrap (fun i => PR (eσ i)) inpU (PR 10) KxU HL.uniP 5 (vA 64 4) (vA 64 5))

/-- The approximations `⌊2^j k / (L − t)⌋` (where `0 < k ≤ L − t`). -/
def Aone (L t k j : ℕ) : ℤ := if k ≤ L - t ∧ t < L then ((2 ^ j * k / (L - t) : ℕ) : ℤ) else 0

theorem Aone_size (L t k j : ℕ) : Nat.size (Aone L t k j).natAbs ≤ j + 1 := by
  unfold Aone
  split_ifs with h
  · rw [Int.natAbs_natCast]
    have h1 : 2 ^ j * k / (L - t) ≤ 2 ^ j :=
      Nat.div_le_of_le_mul (by rw [mul_comm (L - t)]; exact Nat.mul_le_mul_left _ h.1)
    exact Nat.size_le.2 (lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  · simp

theorem floor_div_approx (q r : ℕ) (hr : 0 < r) : |((q / r : ℕ) : ℝ) - (q : ℝ) / r| ≤ 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ((q / r : ℕ) : ℝ) ≤ (q : ℝ) / r := Nat.cast_div_le
  have h2 : q < (q / r + 1) * r := by
    have := Nat.div_add_mod q r
    have := Nat.mod_lt q hr
    rw [add_mul, one_mul, mul_comm]; omega
  have h3 : (q : ℝ) / r < ((q / r : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hr']; exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- The per-round cost bound the uniform coin program needs (declared work `1 · (j + 2)^e`). -/
def UniCost (kk b₀ n e : ℕ) (Ka : ℝ≥0∞) : Prop :=
  ∀ j, (detK kk b₀ (KxU.steps + 12 * κU n j + HL.uniS j + 9 * 51 + 40)
      (max (max (j + 1) (n * n + n)) (Nat.size (HL.VB (2 ^ κU n j) 1)))
      (max 3 (max KxU.mc HL.uniP.cmx)) (max 30 KxU.nn) : ℝ≥0∞) ≤ Ka * ((1 * (1 + j + 1) ^ e : ℕ) + 1)

set_option maxHeartbeats 1000000 in
/-- **The uniform coin's approximation program** at a loop state with `0 < k ≤ L − t`. -/
theorem apxU_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {kk b₀ e : ℕ}
    {Ka : ℝ≥0∞} (hKa : UniCost kk b₀ n e Ka)
    {t k : ℕ} {a : Fin n} {rest : List (Fin n)} {S : Finset (Fin n)}
    (hdrop : ((v.cands d u).sort (· ≤ ·)).drop t = a :: rest) (hk : 0 < k) (hkr : k ≤ rest.length + 1)
    (hS : S ⊆ (((v.cands d u).sort (· ≤ ·)).take t).toFinset) (j uu : ℕ) (huu : uu < 2 ^ j) :
    Impl ((apxU).den kk b₀
        (apE (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) t k (encE S) 1) (j, uu)))
      (Rand.work 1 (1 + j))
      (fun _ => apA (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) t k (encE S) 1)
        (Aone (v.cands d u).card t k) j uu) Ka e := by
  set L := (v.cands d u).card with hLd
  set σ₀ := propB n d (encE v.E) (encA v.A) u L with hσ₀
  set σ := stP σ₀ t k (encE S) 1 with hσ
  have hlen := (drop_cons_facts hdrop).1
  have hLl : ((v.cands d u).sort (· ≤ ·)).length = L := Finset.length_sort _
  have hLn : L ≤ n := (Finset.card_le_univ _).trans (by simp)
  have htL : t < L := by omega
  have hkL : k ≤ L - t := by omega
  have hkn : k ≤ n := by omega
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hSl := encE_lt S
  have hu : (u : ℕ) < n := u.2
  have hmσ : msz σ ≤ n * n + n :=
    msz_stP σ₀ t k (encE S) 1 (msz_propB hd hE hA hu.le hLn) ((size_le_self'' t).trans (by nlinarith))
      ((size_le_self'' k).trans (by nlinarith)) ((size_le_of_lt_pow hSl).trans (by nlinarith))
      (by rw [Nat.size_one]; nlinarith)
  -- the offset
  have hκ : n * n + n + j + 2 ≤ κU n j := by unfold κU; omega
  have hpowle : ∀ x, x ≤ κU n j → 2 ^ x ≤ 2 ^ κU n j := fun x hx => Nat.pow_le_pow_right (by norm_num) hx
  have hnn : n < 2 ^ n := Nat.lt_two_pow_self
  have hO2 : 2 < 2 ^ κU n j := by
    have := hpowle 2 (by unfold κU; omega); have : 2 < 2 ^ 2 := by norm_num
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ κU n j := hpowle 2 (by unfold κU; omega)
  have h2j : 2 ^ j < 2 ^ κU n j := Nat.pow_lt_pow_right (by norm_num) (by unfold κU; omega)
  have hpow : 2 ^ j * k < 2 ^ κU n j := by
    calc 2 ^ j * k < 2 ^ j * 2 ^ n := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 2 ^ (j + n) := by rw [pow_add]
      _ ≤ 2 ^ κU n j := hpowle _ (by unfold κU; nlinarith)
  have hLO : L < 2 ^ κU n j := lt_of_le_of_lt hLn (hnn.trans_le (hpowle n (by unfold κU; nlinarith)))
  have hjO : j < 2 ^ κU n j := Nat.lt_two_pow_self.trans h2j
  have hT := HL.uniP_HT (L := 1) Nat.one_le_two_pow hO2 htL h2j hpow hLO hjO
  -- values of the coin state
  have hσ0 : σ 0 = n := by simp [hσ, stP, hσ₀, propB]
  have hz : ∀ i, σ (eσ i) = 0 := fun i => by
    rw [hσ, stP_high _ _ _ _ _ (by show 9 ≤ 13 + (i : ℕ); omega), hσ₀,
      propB_high _ _ _ _ _ _ (by show 10 ≤ 13 + (i : ℕ); omega)]
  have hσT : σ 10 = 0 := by rw [hσ, stP_high _ _ _ _ _ (by decide), hσ₀, propB_high _ _ _ _ _ _ (by decide)]
  have hK : KxU.eval (Function.update (apE σ (j, uu)) (Fin.natAdd 7 10) 1) = κU n j := by
    have e1 : Function.update (apE σ (j, uu)) (Fin.natAdd 7 10) 1 (vA 64 0) = j := by
      rw [Function.update_of_ne (HL.natAdd_ne_vA _ _).symm, HL.apE_vA0]
    have e2 : Function.update (apE σ (j, uu)) (Fin.natAdd 7 10) 1 (PR 0) = n := by
      rw [Function.update_of_ne (show PR 0 ≠ Fin.natAdd 7 10 by decide), HL.apE_natAdd, hσ0]
    simp only [KxU, RM.LE.eval, BOp.f, e1, e2, κU]
  have hg := good_initSt (b := 6) (L := 1) (O := 2 ^ κU n j) inpU (apE σ (j, uu))
    (Nat.pow_le_pow_right (by norm_num) ((HL.msz_apE σ huu).trans ((max_le_max le_rfl hmσ).trans
      (max_le (by omega) (by omega)))))
  have hsrc : ∀ (x : Fin 40) (r : Fin 64), inpU x = some (PR r) → HL.srcV inpU (apE σ (j, uu)) x = σ r :=
    fun x r h => by rw [srcV_some h, HL.apE_natAdd]
  have hpre : HL.UIn j k L t (HL.initSt inpU (apE σ (j, uu))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [HL.initSt]
    · rw [srcV_some (inp := inpU) (x := 37) (r := vA 64 0) rfl, HL.apE_vA0]
    · rw [hsrc 26 6 rfl]; simp [hσ]
    · rw [hsrc 24 9 rfl]; simp [hσ, stP, hσ₀, propB]
    · rw [hsrc 25 5 rfl]; simp [hσ]
  have hpost : ∀ τ' : HL.St 40 6, τ'.s 5 = ((2 ^ j * k / (L - t) : ℕ) : ℤ) → τ'.s 5 = Aone L t k j :=
    fun τ' h => by rw [h]; unfold Aone; rw [if_pos ⟨hkL, htL⟩]
  have hcostb : (detK kk b₀ (KxU.steps + 12 * κU n j + HL.uniS j + 9 * (40 + 6 + 5) + 40)
      (max (max (j + 1) (msz σ)) (Nat.size (HL.VB (2 ^ κU n j) 1)))
      (max 3 (max KxU.mc HL.uniP.cmx)) (max 30 KxU.nn) : ℝ≥0∞) ≤ Ka * ((1 * (1 + j + 1) ^ e : ℕ) + 1) := by
    refine le_trans ?_ (hKa j)
    exact_mod_cast HL.detK_mono (k := kk) (b₀ := b₀) le_rfl (max_le_max (max_le_max le_rfl hmσ) le_rfl)
      le_rfl le_rfl
  have hT10 : ∀ i, eσ i ≠ 10 := fun i h => by
    have : (eσ i : ℕ) = 10 := congrArg Fin.val h
    simp only [eσ] at this; omega
  have key := HL.hlApx_impl (a := 40) (b' := 6) (ab := 64) kk b₀ eσ eσ_inj inpU 10 KxU HL.uniP 5
    hT10 inpU_ok σ hz hσT (Aone L t k) 1 j uu huu Ka e
    (O := 2 ^ κU n j) (L := 1) (κ := κU n j) (S := HL.uniS j) (Pre := HL.UIn j k L t)
    (Post := fun τ' => τ'.s 5 = ((2 ^ j * k / (L - t) : ℕ) : ℤ)) hK rfl hT hg hpre hpost hcostb
  exact key

/-! ### The uniform loop -/

theorem Aone_approx {α : Type} [DecidableEq α] {L t : ℕ} {a : α} {rest : List α} (hlen : t + rest.length + 1 = L) {k : ℕ} (hk : 0 < k)
    (hkr : k ≤ rest.length + 1) (j : ℕ) :
    |(Aone L t k j : ℝ) - 2 ^ j * cbX (fun _ => (1 : ℝ)) a rest k| ≤ 1 := by
  have hr : L - t = rest.length + 1 := by omega
  unfold Aone
  rw [if_pos ⟨by omega, by omega⟩, cbX_ones a rest k hk hkr, hr]
  have h := floor_div_approx (2 ^ j * k) (rest.length + 1) (by omega)
  push_cast at h ⊢
  rwa [mul_div_assoc] at h

/-- **The loop's hypotheses at a node, with unit weights.** -/
theorem uniCbHyp {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {kk b₀ e : ℕ} (he : 53 ≤ e)
    {Ka : ℝ≥0∞} (hKa : UniCost kk b₀ n e Ka) :
    CbHyp kk b₀ apxU addLS ((v.cands d u).sort (· ≤ ·)) (fun _ => (1 : ℝ)) (v.resDeg d u) 1
      (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) encE (WA n) (SA n) CA
      (Aone (v.cands d u).card) Ka e := by
  have hLn : (v.cands d u).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hk₀ : v.resDeg d u ≤ n := (Nat.sub_le _ _).trans hd
  have hW := size_WA n
  have hu : (u : ℕ) < n := u.2
  refine ⟨le_rfl, he, by simp [propB, Finset.length_sort], Finset.sort_nodup _ _, ?_, ?_, ?_, ?_, by nlinarith,
    addLS_mc, by unfold CA; omega, ?_, ?_, ?_, ?_⟩
  · exact (msz_propB hd (encE_lt _) (encA_lt _) hu.le hLn).trans hW
  · rw [Finset.length_sort]
    exact ((size_le_self'' _).trans (by omega : (v.cands d u).card + 1 ≤ n + 1)).trans (by nlinarith)
  · exact ((size_le_self'' _).trans hk₀).trans (by nlinarith)
  · intro S _; exact (size_le_of_lt_pow (encE_lt S)).trans (by nlinarith)
  · intro t a rest k hdrop hk hkr j
    have hlen := (drop_cons_facts hdrop).1
    rw [Finset.length_sort] at hlen
    exact Aone_approx hlen hk hkr j
  · intro t k j; exact (Aone_size _ t k j).trans (by omega)
  · intro t a rest k S hdrop hk hkr hS j uu huu
    exact apxU_impl v u hn hd hKa hdrop hk hkr hS j uu huu
  · intro t a rest k S hdrop _ hkk hS
    exact addLS_run v u hn hd hdrop hS (hkk.trans hk₀)

/-- **The uniform loop implements the conditional-Bernoulli law with unit weights.** -/
theorem uniCB_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {kk b₀ e : ℕ} (he : 53 ≤ e)
    {Ka : ℝ≥0∞} (hKa : UniCost kk b₀ n e Ka) (hne : (v.cands d u).Nonempty) :
    Impl ((cbLoopRS apxU addLS).den kk b₀
        (cbE (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length encE
          ((v.cands d u).sort (· ≤ ·), v.resDeg d u, ∅)))
      (condBernoulli ((v.cands d u).sort (· ≤ ·)) (fun _ => (1 : ℝ)) (v.resDeg d u) 1)
      (cbOut (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length
        (v.resDeg d u) encE) (KcbLoop Ka kk b₀ (WA n) (SA n) CA e addLS) e :=
  cbLoop_impl (uniCbHyp v u hn hd he hKa) (decE n) decE_encE (by
    intro h
    have := congrArg List.length h
    rw [Finset.length_sort, List.length_nil] at this
    exact Finset.card_ne_zero.2 hne this)

/-! ### The uniform coin's per-round cost -/

def CcU : ℕ := max 3 (max KxU.mc HL.uniP.cmx)
def NnU : ℕ := max 30 KxU.nn

theorem KxU_steps : KxU.steps = 13 := by simp [KxU, RM.LE.steps]

/-- The uniform coin's per-round constant. -/
def KaU (kk b₀ n : ℕ) : ℕ := 2 ^ 11 * opc kk 0 * ((b₀ + 1) * (NnU + 1) * (CcU + 3) * 4) ^ 53 * (n * n + n + 8) ^ 54

theorem assoc_U (a b x K : ℕ) : (a * K) * (b * (x * K ^ 53)) = a * b * x * K ^ 54 := by ring

set_option maxHeartbeats 1000000 in
/-- **The uniform coin's per-round cost is paid by the declared work `(j + 2)^e`**, for `e ≥ 54`. -/
theorem uniCost_holds (kk b₀ n e : ℕ) (he : 54 ≤ e) : UniCost kk b₀ n e (KaU kk b₀ n : ℝ≥0∞) := by
  intro j
  set K := j + n * n + n + 8 with hKd
  set S := KxU.steps + 12 * κU n j + HL.uniS j + 9 * 51 + 40 with hS
  set W := max (max (j + 1) (n * n + n)) (Nat.size (HL.VB (2 ^ κU n j) 1)) with hW
  have hSb : S ≤ 2 ^ 11 * K := by rw [hS, KxU_steps]; unfold κU HL.uniS; omega
  have hVB : Nat.size (HL.VB (2 ^ κU n j) 1) = (κU n j + 2) * 2 + 1 := by
    unfold HL.VB
    rw [show 4 * 2 ^ κU n j = 2 ^ (κU n j + 2) by rw [pow_add]; ring, ← pow_mul, Nat.size_pow]
  have hWb : W + 1 ≤ 4 * K := by rw [hW, hVB]; unfold κU; omega
  set Y := max 30 KxU.nn * (W + max 3 (max KxU.mc HL.uniP.cmx) + 1) + W with hY
  have hY2 : Y + 2 ≤ (NnU + 1) * (CcU + 3) * (4 * K) := by
    show NnU * (W + CcU + 1) + W + 2 ≤ _
    have a1 : NnU * (W + CcU + 1) + W + 2 ≤ (NnU + 1) * (W + CcU + 3) := by nlinarith
    have a2 : W + CcU + 3 ≤ (CcU + 3) * (W + 1) := by nlinarith
    calc NnU * (W + CcU + 1) + W + 2 ≤ (NnU + 1) * (W + CcU + 3) := a1
      _ ≤ (NnU + 1) * ((CcU + 3) * (W + 1)) := Nat.mul_le_mul_left _ a2
      _ ≤ (NnU + 1) * ((CcU + 3) * (4 * K)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWb)
      _ = _ := by ring
  set B := max b₀ (max 1 Y) with hB
  have hB1 : B + 1 ≤ (b₀ + 1) * (NnU + 1) * (CcU + 3) * 4 * K := by
    calc B + 1 ≤ (b₀ + 1) * (Y + 2) := max_succ_le b₀ Y
      _ ≤ (b₀ + 1) * ((NnU + 1) * (CcU + 3) * (4 * K)) := Nat.mul_le_mul_left _ hY2
      _ = _ := by ring
  have hopc : opc kk B ≤ opc kk 0 * (B + 1) ^ 53 := opc_scale kk B
  have hpow : (B + 1) ^ 53 ≤ ((b₀ + 1) * (NnU + 1) * (CcU + 3) * 4) ^ 53 * K ^ 53 := by
    calc (B + 1) ^ 53 ≤ ((b₀ + 1) * (NnU + 1) * (CcU + 3) * 4 * K) ^ 53 := Nat.pow_le_pow_left hB1 _
      _ = _ := by rw [mul_pow]
  have hKj : K ≤ (j + 1) * (n * n + n + 8) := by
    rw [hKd]
    have : (j + 1) * (n * n + n + 8) = j * (n * n + n + 8) + (n * n + n + 8) := by ring
    rw [this]
    have : j ≤ j * (n * n + n + 8) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hje : (j + 1) ^ 54 ≤ 1 * (1 + j + 1) ^ e := by
    rw [one_mul]
    exact (Nat.pow_le_pow_left (by omega) 54).trans (Nat.pow_le_pow_right (by omega) he)
  have hK54 : K ^ 54 ≤ (n * n + n + 8) ^ 54 * (1 * (1 + j + 1) ^ e) := by
    calc K ^ 54 ≤ ((j + 1) * (n * n + n + 8)) ^ 54 := Nat.pow_le_pow_left hKj _
      _ = (n * n + n + 8) ^ 54 * (j + 1) ^ 54 := by rw [mul_pow, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hje
  have hdet : detK kk b₀ S W (max 3 (max KxU.mc HL.uniP.cmx)) (max 30 KxU.nn) ≤ KaU kk b₀ n * (1 * (1 + j + 1) ^ e) := by
    unfold detK
    rw [← hY, ← hB]
    calc S * opc kk B ≤ (2 ^ 11 * K) * (opc kk 0 * (((b₀ + 1) * (NnU + 1) * (CcU + 3) * 4) ^ 53 * K ^ 53)) :=
          Nat.mul_le_mul hSb (hopc.trans (Nat.mul_le_mul_left _ hpow))
      _ = 2 ^ 11 * opc kk 0 * ((b₀ + 1) * (NnU + 1) * (CcU + 3) * 4) ^ 53 * K ^ 54 := assoc_U _ _ _ _
      _ ≤ 2 ^ 11 * opc kk 0 * ((b₀ + 1) * (NnU + 1) * (CcU + 3) * 4) ^ 53 *
          ((n * n + n + 8) ^ 54 * (1 * (1 + j + 1) ^ e)) := Nat.mul_le_mul_left _ hK54
      _ = KaU kk b₀ n * (1 * (1 + j + 1) ^ e) := assoc_R _ _ _
  calc (detK kk b₀ S W (max 3 (max KxU.mc HL.uniP.cmx)) (max 30 KxU.nn) : ℝ≥0∞)
      ≤ ((KaU kk b₀ n * (1 * (1 + j + 1) ^ e) : ℕ) : ℝ≥0∞) := by exact_mod_cast hdet
    _ ≤ (KaU kk b₀ n : ℝ≥0∞) * ((1 * (1 + j + 1) ^ e : ℕ) + 1) := by push_cast; gcongr; exact le_self_add

end

end FullParams

end RegularSampling
