/-
  M5, formula nodes: the formula part's setup (`SetupSpec`).

  The setup program `HL.setP` (on the parameters' numerators and denominators `setK`) computes the exposed vertex,
  the envelope `B̃` as a reduced fraction and `2 m²`; here its values are identified with `RegNode.exposed`,
  `Θ.Btilde` and `slack` (`FormSetMath`).
-/
import RegularSampling.Full.FormOut
import RegularSampling.Full.PropGlue
import RegularSampling.Full.FormSetMath
import RegularSampling.Machine.RM.HLSetSafe

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseNode

noncomputable section

/-- The parameters' numerators and denominators, as the setup program reads them. -/
def setK (Θ : FullParams) : HL.SetK :=
  ⟨qn Θ.ε, qd Θ.ε, qn Θ.K, qd Θ.K, qn Θ.ηZ, qd Θ.ηZ, qn Θ.δZ, qd Θ.δZ, qn Θ.Cstar, qd Θ.Cstar, qn Θ.Cenv,
    qd Θ.Cenv, qn Θ.Bstar, qd Θ.Bstar⟩

/-! ### Folds along a map -/

theorem amStep_map {α β : Type} [LinearOrder α] [LinearOrder β] (g : α → ℚ) (g' : β → ℚ) (R : α → β) :
    ∀ (L : List α) (a : α), (∀ x ∈ a :: L, g x = g' (R x)) →
      R (L.foldl (amStep g) a) = (L.map R).foldl (amStep g') (R a)
  | [], _, _ => rfl
  | x :: L, a, h => by
    simp only [List.foldl_cons, List.map_cons]
    have hx : g x = g' (R x) := h x (by simp)
    have ha : g a = g' (R a) := h a (by simp)
    have e : R (amStep g a x) = amStep g' (R a) (R x) := by
      unfold amStep; rw [hx, ha]; split_ifs <;> rfl
    rw [← e]
    refine amStep_map g g' R L (amStep g a x) (fun y hy => ?_)
    rcases List.mem_cons.1 hy with e' | e'
    · rw [e']; unfold amStep; split_ifs
      · exact hx
      · exact ha
    · exact h y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e'))

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun q => l.getD q 0) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]

/-! ### Formula nodes -/

section Facts

variable (Θ : FullParams) {n d : ℕ} (v : RegNode n)

/-- At formula nodes the degrees are strictly between `0` and `m − 1`, and `Q, P, R̄ > 0`. -/
theorem formula_pos (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    {j : Fin n} (hj : j ∈ v.residual) :
    0 < n - 1 ∧ 0 < d * (v.m - 1) ∧ 0 < Rb n d v.m ∧ 0 < v.resDeg d j ∧ v.resDeg d j < v.m - 1 := by
  obtain ⟨h1, -, h3⟩ := Θ.nonsevere_facts (Θ.severe_false_of_formula hform hj)
  have hε : (0 : ℚ) < Θ.ε := hΘ.1.ε_pos
  have hr : 0 < ratio d v j := by linarith
  have hc : 0 < coratio d v j := by linarith
  unfold ratio at hr
  unfold coratio at hc
  have hy0 : (0 : ℚ) ≤ v.resDeg d j := by positivity
  have hD : 0 < Dm d v := by
    rcases div_pos_iff.1 hr with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · linarith
  have hy : 0 < v.resDeg d j := by
    rcases div_pos_iff.1 hr with ⟨h, -⟩ | ⟨h, -⟩
    · exact_mod_cast h
    · linarith
  rw [Dm_eq] at hD
  have hQ : n - 1 ≠ 0 := fun h => by rw [if_pos h] at hD; exact lt_irrefl _ hD
  rw [if_neg hQ] at hD
  have hP : 0 < d * (v.m - 1) := by
    rcases Nat.eq_zero_or_pos (d * (v.m - 1)) with h | h
    · rw [h] at hD; simp at hD
    · exact h
  have hd : d ≤ n - 1 := by omega
  have hDb0 : 0 ≤ Dbar d v := by
    rw [Dbar_eq d v hd]; positivity
  have hnum : (0 : ℚ) < ((v.m - 1 : ℕ) : ℚ) - v.resDeg d j ∧ 0 < Dbar d v := by
    rcases div_pos_iff.1 hc with h | ⟨-, h⟩
    · exact h
    · linarith
  have hyl : v.resDeg d j < v.m - 1 := by
    have := hnum.1
    have : (v.resDeg d j : ℚ) < ((v.m - 1 : ℕ) : ℚ) := by linarith
    exact_mod_cast this
  have hR : 0 < Rb n d v.m := by
    have h := hnum.2
    rw [Dbar_eq d v hd] at h
    rcases Nat.eq_zero_or_pos (Rb n d v.m) with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  exact ⟨by omega, hP, hR, hy, hyl⟩

end Facts

/-! ### The setup's values -/

section Bridge

variable (Θ : FullParams) {n d : ℕ} (v : RegNode n)

theorem mS_enc : HL.mS n (encE v.E) = v.m := mOf_enc v

theorem yS_enc (a : Fin v.m) : HL.yS n d (encE v.E) (encA v.A) a = v.resDeg d (ep v a) := by
  unfold HL.yS; rw [resR_enc, rdY_enc]

theorem scK_eq (hQ : n - 1 ≠ 0) (m y : ℕ) : HL.scK Θ.setK n d m y = Θ.scN n d m y := by
  simp only [HL.scK, HL.f1K, HL.f2K, HL.f3K, scN, Rb, Sb, if_neg hQ, setK]

/-- Counting over positions is counting over residual vertices. -/
theorem card_positions (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    ((Finset.range (HL.mS n (encE v.E))).filter fun p =>
      P (HL.resR (encE v.E) n p) (HL.yS n d (encE v.E) (encA v.A) p)).card =
      (v.residual.filter fun j : Fin n => P (j : ℕ) (v.resDeg d j)).card := by
  have hm := mS_enc v
  refine Finset.card_bij (fun p hp => (ep v ⟨p, by
      rw [Finset.mem_filter, Finset.mem_range, hm] at hp; exact hp.1⟩ : Fin n)) ?_ ?_ ?_
  · intro p hp
    have hp' := hp
    rw [Finset.mem_filter, Finset.mem_range, hm] at hp'
    refine Finset.mem_filter.2 ⟨ep_mem v _, ?_⟩
    have e1 := resR_enc v ⟨p, hp'.1⟩
    have e2 := yS_enc v (d := d) ⟨p, hp'.1⟩
    simp only at e1 e2
    rw [← e1, ← e2]; exact hp'.2
  · intro p hp q hq h
    have := ep_inj v h
    simpa using congrArg Fin.val this
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hjE : j ∉ v.E := by simpa [RegNode.residual] using hj.1
    obtain ⟨a, ha⟩ := ep_surj v hjE
    refine ⟨a.val, ?_, by simp [ha]⟩
    rw [Finset.mem_filter, Finset.mem_range, hm]
    refine ⟨a.2, ?_⟩
    have e1 := resR_enc v a
    have e2 := yS_enc v (d := d) a
    rw [e1, e2, ha]; exact hj.2

end Bridge


section Exposed

variable (Θ : FullParams) {n d : ℕ} (v : RegNode n)

theorem tyCode_eq_four {t : NodeType} : tyCode t = 4 ↔ t = .outOfBand := by
  cases t <;> simp [tyCode]

/-- **The computed exposed vertex is the exposed vertex.** -/
theorem uS_eq (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) :
    HL.uS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) = (RegNode.exposed (Θ.rule d) v h : ℕ) := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨hQ, hP, hR, -, -⟩ := Θ.formula_pos v hΘ h2 hform hj0
  have hm : 0 < v.m := Finset.card_pos.2 ⟨j0, hj0⟩
  have hmS := mS_enc v
  obtain ⟨u₀, L, hL⟩ : ∃ u₀ L, posL v = u₀ :: L := by
    cases hp : posL v with
    | nil => have := length_posL v; rw [hp] at this; simp at this; omega
    | cons u₀ L => exact ⟨u₀, L, rfl⟩
  rw [Θ.exposed_scan d v ⟨j0, hj0⟩ hL]
  have hR0 : HL.resR (encE v.E) n 0 = u₀ := by
    have e := resR_enc v ⟨0, hm⟩
    simp only at e
    rw [e]
    unfold ep
    simp [hL]
  unfold HL.uS
  by_cases ht : Θ.nodeType d v = .outOfBand
  · rw [if_pos ((tyCode_eq_four).2 ht), if_pos ht]
    unfold HL.bestP
    set g' : ℕ → ℚ := fun x => if hx : x < n then Θ.score d v ⟨x, hx⟩ else 0 with hg'
    have hagree : ∀ x ∈ 0 :: List.range (HL.mS n (encE v.E)),
        HL.gP Θ.setK n d (HL.mS n (encE v.E)) (HL.yS n d (encE v.E) (encA v.A)) x =
          g' (HL.resR (encE v.E) n x) := by
      intro x hx
      have hxm : x < v.m := by
        rcases List.mem_cons.1 hx with e | e
        · omega
        · rw [List.mem_range, hmS] at e; exact e
      have e1 := resR_enc v ⟨x, hxm⟩
      have e2 := yS_enc v (d := d) ⟨x, hxm⟩
      simp only at e1 e2
      have hmem := ep_mem v ⟨x, hxm⟩
      obtain ⟨-, -, -, hy1, hy2⟩ := Θ.formula_pos v hΘ h2 hform hmem
      rw [e1, hg']
      simp only [Fin.is_lt, dite_true, Fin.eta]
      unfold HL.gP
      rw [e2, hmS, scK_eq Θ (by omega), Θ.score_eq v _ hΘ.1.ε_pos (by linarith [hΘ.1.K_ge]) (by omega) hQ hP hR hy1
        hy2]
    rw [amStep_map _ g' _ _ 0 hagree]
    have hrange : (List.range (HL.mS n (encE v.E))).map (HL.resR (encE v.E) n) = (posL v).map Fin.val := by
      have := map_getD_range (resL (encE v.E) n)
      unfold HL.resR HL.mS
      rw [this, resL_enc]
    rw [hrange, hR0, hL]
    refine (amStep_map (Θ.score d v) g' Fin.val (u₀ :: L) u₀ (fun x _ => ?_)).symm
    simp [hg', x.2]
  · rw [if_neg (fun e => ht ((tyCode_eq_four).1 e)), if_neg ht]
    exact hR0

end Exposed


section Envelope

variable (Θ : FullParams) {n d : ℕ} (v : RegNode n)

theorem nsK_iff (hQ : n - 1 ≠ 0) (m y : ℕ) : HL.nsK Θ.setK n d m y ↔ Θ.nsN n d m y := by
  unfold HL.nsK nsN HL.aK HL.SetK.cK cKN
  simp only [setK, Sb, Rb, if_neg hQ]
  have e1 : 2 * qn Θ.K * qd Θ.K * (d * (m - 1)) = 2 * qn Θ.K * (qd Θ.K * (d * (m - 1))) := by ring
  have e2 : (y * (n - 1) * qd Θ.K + (2 * qd Θ.K + 4 * qn Θ.K) * (n - 1)) * qd Θ.K =
      (qd Θ.K * (y * (n - 1)) + (2 * qd Θ.K + 4 * qn Θ.K) * (n - 1)) * qd Θ.K := by ring
  rw [e1, e2]

theorem dvK_iff (hQ : n - 1 ≠ 0) (m y : ℕ) : HL.dvK Θ.setK n d m y ↔ devN Θ.ηZ 2 n d m y := by
  unfold HL.dvK devN absN
  simp only [setK, if_neg hQ]
  have e : 2 * qd Θ.ηZ * (n - 1) = 2 * (qd Θ.ηZ * (n - 1)) := by ring
  rw [e]

theorem c1K_iff (m : ℕ) : HL.c1K Θ.setK n d m ↔ Θ.c1N n d m := by
  unfold HL.c1K c1N
  simp only [setK]
  have e1 : d * (m - 2) * (d * (m - 2)) * qd Θ.Cstar ^ 2 = (d * (m - 2)) ^ 2 * qd Θ.Cstar ^ 2 := by ring
  have e2 : (n - 1) * (n - 1) * (m - 1) * qn Θ.Cstar ^ 2 = qn Θ.Cstar ^ 2 * (m - 1) * (n - 1) ^ 2 := by ring
  rw [e1, e2]

/-- The near-severe count is positive iff a residual vertex other than `u` is near-severe. -/
theorem nsS_pos_iff (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    (t : ℕ) (u : Fin n) (hu : HL.uS Θ.setK n d (encE v.E) (encA v.A) t = u) :
    0 < HL.nsS Θ.setK n d (encE v.E) (encA v.A) t ↔ ∃ j ∈ v.residual.erase u, Θ.nearSevere d v j = true := by
  have hc := card_positions v (d := d)
    (fun a y => a ≠ HL.uS Θ.setK n d (encE v.E) (encA v.A) t ∧ HL.nsK Θ.setK n d (HL.mS n (encE v.E)) y)
  unfold HL.nsS
  rw [hc, Finset.card_pos, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨j, hj, hne, hns⟩
    obtain ⟨hQ, hP, hR, hy1, hy2⟩ := Θ.formula_pos v hΘ h2 hform hj
    refine ⟨j, Finset.mem_erase.2 ⟨fun e => hne (by rw [hu, e]), hj⟩, ?_⟩
    rw [mS_enc, nsK_iff Θ (by omega)] at hns
    exact (Θ.nearSevere_iff v j hΘ.1.ε_pos (by linarith [hΘ.1.K_ge]) (by omega) hQ hP hR (by omega)).2 hns
  · rintro ⟨j, hj, hns⟩
    obtain ⟨hju, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hQ, hP, hR, hy1, hy2⟩ := Θ.formula_pos v hΘ h2 hform hj
    refine ⟨j, hj, fun e => hju (Fin.ext (by rw [e, hu])), ?_⟩
    rw [mS_enc, nsK_iff Θ (by omega)]
    exact (Θ.nearSevere_iff v j hΘ.1.ε_pos (by linarith [hΘ.1.K_ge]) (by omega) hQ hP hR (by omega)).1 hns

/-- The deviant count. -/
theorem dvS_eq (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) :
    HL.dvS Θ.setK n d (encE v.E) (encA v.A) = (deviants d v Θ.ηZ 2).card := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨hQ, -, -, -, -⟩ := Θ.formula_pos v hΘ h2 hform hj0
  have hc := card_positions v (d := d) (fun _ y => HL.dvK Θ.setK n d (HL.mS n (encE v.E)) y)
  unfold HL.dvS
  rw [hc]
  unfold deviants
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  rw [mS_enc, dvK_iff Θ (by omega), ← dev_iff d v Θ.ηZ hΘ.1.ηZ_pos.le]
  push_cast; rfl

/-- **`mayFB` as computed.** -/
theorem mayK_iff (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) (t : ℕ) (u : Fin n) (hu : HL.uS Θ.setK n d (encE v.E) (encA v.A) t = u) :
    HL.mayK Θ.setK n d (HL.mS n (encE v.E)) (HL.nsS Θ.setK n d (encE v.E) (encA v.A) t)
      (HL.dvS Θ.setK n d (encE v.E) (encA v.A)) ↔ Θ.mayFB d v u = true := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨hQ, -, -, -, -⟩ := Θ.formula_pos v hΘ h2 hform hj0
  unfold HL.mayK mayFB nearZ2
  rw [mS_enc, c1K_iff, ← Θ.c1_iff v hΘ.2.1 hQ, nsS_pos_iff Θ v hΘ h2 hform t u hu,
    dvS_eq Θ v hΘ h2 hform ⟨j0, hj0⟩]
  simp only [setK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  rw [Θ.nearZ2_iff v hΘ.1.δZ_pos.le]

/-- **The exponent as computed.** -/
theorem kK_eq (hΘ : Θ.Supported) (hQ : 0 < n - 1) :
    HL.kK Θ.setK n d v.m = ⌈Θ.Cenv * Dm d v⌉₊ := by
  rw [Θ.ceil_env v hΘ.2.2.2.1 hQ]; rfl

end Envelope


section Btilde

variable (Θ : FullParams) {n d : ℕ} (v : RegNode n)

theorem tS_pos (t : ℕ) : 0 < HL.tS Θ.setK n d (encE v.E) (encA v.A) t := by
  unfold HL.tS; split_ifs
  · exact Nat.pos_of_ne_zero (by positivity)
  · exact Nat.one_pos

theorem btilde_eq (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) (t : ℕ) (u : Fin n) (hu : HL.uS Θ.setK n d (encE v.E) (encA v.A) t = u) :
    Θ.Btilde d v u = Θ.Bstar * (HL.tS Θ.setK n d (encE v.E) (encA v.A) t : ℚ) := by
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨hQ, -, -, -, -⟩ := Θ.formula_pos v hΘ h2 hform hj0
  have hmk := mayK_iff Θ v hΘ h2 hform ⟨j0, hj0⟩ t u hu
  unfold Btilde HL.tS
  by_cases hm : Θ.mayFB d v u = true
  · rw [if_pos hm, if_pos (hmk.2 hm), mS_enc, kK_eq Θ v hΘ hQ]; push_cast; ring
  · rw [if_neg hm, if_neg (fun e => hm (hmk.1 e))]; simp

/-- **`B̃` as computed**: the reduced numerator and denominator. -/
theorem btilde_num_den (hΘ : Θ.Supported) (h2 : 2 * d ≤ n - 1) (hform : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) (t : ℕ) (u : Fin n) (hu : HL.uS Θ.setK n d (encE v.E) (encA v.A) t = u) :
    (Θ.Btilde d v u).num.toNat = Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) t /
        HL.gS Θ.setK n d (encE v.E) (encA v.A) t ∧
      (Θ.Btilde d v u).den = Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) t := by
  rw [btilde_eq Θ v hΘ h2 hform h t u hu]
  have hB : 0 < Θ.Bstar := by linarith [hΘ.2.2.1]
  exact mul_nat_num_den Θ.Bstar hB _ (tS_pos Θ v t)

end Btilde


/-! ### The program -/

section Prog

variable (X : ℕ) (hX : 64 ≤ X)

/-- The HL program's registers in the scratch region. -/
def embS (i : Fin (40 + 6 + 5)) : Fin (NF X) := scF X (Fin.castLE (by omega) i)

def rTS : Fin (NF X) := scF X ⟨51, by omega⟩

/-- The negative part's register (it stays `0`). -/
def onS : Fin (NF X) := scF X ⟨52, by omega⟩

/-- The setup's inputs: `n, d, E, A` and the type code. -/
def inpS : Fin 40 → Option (Fin (NF X)) := fun x =>
  if x = 32 then some (hdF X 0) else if x = 33 then some (hdF X 1) else if x = 34 then some (hdF X 2)
  else if x = 35 then some (hdF X 3) else if x = 37 then some (hdF X 14) else none

/-- `κ = n² + 2 (n + c)² + 40 (n + c) + 1`. -/
def kap (c n : ℕ) : ℕ := n * n + 2 * (n + c) * (n + c) + 40 * (n + c) + 1

def KS (c : ℕ) : RM.LE (NF X) :=
  .bin .add (.bin .add (.bin .add (.bin .mul (.var (hdF X 0)) (.var (hdF X 0)))
    (.bin .mul (.bin .mul (.const 2) (.bin .add (.var (hdF X 0)) (.const c))) (.bin .add (.var (hdF X 0)) (.const c))))
    (.bin .mul (.const 40) (.bin .add (.var (hdF X 0)) (.const c)))) (.const 1)

/-- Huber's registers. -/
def hrF (j : Fin (22 + RM.Comp.PR)) : Fin (NF X) := Fin.natAdd 15 (Fin.castAdd (ABr X) j)

/-- One output of the setup program into `op`. -/
def wSet (K : HL.SetK) (res : Fin 40) (op : Fin (NF X)) : LS (NF X) :=
  HL.hlWrap (embS X hX) (inpS X) (rTS X hX) (KS X (K.S + 4)) (HL.setP K) res op (onS X hX)

/-- **The formula part's setup**: `u`, `B̃ₙ`, `B̃_d`, `2 m²` from the setup program, `1`, and `n, d, E, A`. -/
def fSetL (K : HL.SetK) : LS (NF X) :=
  .seq (wSet X hX K 25 (prF X 4)) (.seq (wSet X hX K 12 (hrF X (vW 12))) (.seq (wSet X hX K 13 (hrF X (vW 13)))
    (.seq (wSet X hX K 14 (hrF X (vP 1))) (.seq (.assign (hrF X (vP 0)) (.const 1))
      (.seq (.assign (prF X 0) (.var (hdF X 0))) (.seq (.assign (prF X 1) (.var (hdF X 1)))
        (.seq (.assign (prF X 2) (.var (hdF X 2))) (.assign (prF X 3) (.var (hdF X 3))))))))))

theorem hrF_val (j : Fin (22 + RM.Comp.PR)) : (hrF X j).val = 15 + j.val := by simp [hrF]

theorem KS_eval (c : ℕ) (τ : Fin (NF X) → ℕ) {n : ℕ} (h0 : τ (hdF X 0) = n) : (KS X c).eval τ = kap c n := by
  simp [KS, kap, RM.LE.eval, BOp.f, h0]

theorem initSt_congr {τ τ' : Fin (NF X) → ℕ} (h : ∀ x r, inpS X x = some r → τ r = τ' r) :
    HL.initSt (b := 6) (inpS X) τ = HL.initSt (inpS X) τ' := by
  unfold HL.initSt
  congr 1
  funext x
  unfold HL.srcV
  split
  · rfl
  · next r hr => rw [h x r hr]

/-- **One output of the setup program.** -/
theorem wSet_run (K : HL.SetK) (res : Fin 40) (op : Fin (NF X)) (hop : ∀ x : Fin X, scF X x ≠ op)
    (τ : Fin (NF X) → ℕ) {n : ℕ} (h0 : τ (hdF X 0) = n) (hz : ∀ x : Fin X, τ (scF X x) = 0) {L S : ℕ}
    {Pre Post : HL.St 40 6 → Prop} (h : HL.HT (2 ^ kap (K.S + 4) n) L Pre (HL.setP K) Post S)
    (hg : HL.Good (2 ^ kap (K.S + 4) n) L (HL.initSt (b := 6) (inpS X) τ)) (hpre : Pre (HL.initSt (inpS X) τ))
    {v : ℕ} (hv : ((HL.setP K).exec (HL.initSt (inpS X) τ)).s res = v) :
    LS.Run (wSet X hX K res op) τ (Function.update τ op v)
      ((KS X (K.S + 4)).steps + 12 * kap (K.S + 4) n + S + 9 * (40 + 6 + 5) + 40)
      (max (msz τ) ((kap (K.S + 4) n + 2) * (L + 1) + 1)) := by
  have hemb : Function.Injective (embS X hX) := (scF_inj X).comp (Fin.castLE_injective _)
  have vE : ∀ i, (embS X hX i).val = 132 + i.val := fun i => by simp [embS, scF_val]
  have vT : (rTS X hX).val = 183 := by simp [rTS, scF_val]
  have vO : (onS X hX).val = 184 := by simp [onS, scF_val]
  have eh : ∀ i (k : Fin 15), embS X hX i ≠ hdF X k := fun i k =>
    ne_of_val (by rw [vE, hdF_val]; have := k.isLt; omega)
  have th : ∀ k : Fin 15, rTS X hX ≠ hdF X k := fun k => ne_of_val (by rw [vT, hdF_val]; have := k.isLt; omega)
  have hT : ∀ i, embS X hX i ≠ rTS X hX := fun i => ne_of_val (by rw [vE, vT]; have := i.isLt; omega)
  have hop' : ∀ i, embS X hX i ≠ op := fun i => hop _
  have hon : ∀ i, embS X hX i ≠ onS X hX := fun i => ne_of_val (by rw [vE, vO]; have := i.isLt; omega)
  have hTo : rTS X hX ≠ op := hop _
  have hTn : rTS X hX ≠ onS X hX := ne_of_val (by rw [vT, vO]; decide)
  have hon' : op ≠ onS X hX := (hop _).symm
  have hinp : ∀ x r, inpS X x = some r → (∀ i, embS X hX i ≠ r) ∧ r ≠ rTS X hX := by
    intro x r hx
    unfold inpS at hx
    split_ifs at hx <;> (obtain rfl := Option.some.inj hx) <;> exact ⟨fun i => eh i _, (th _).symm⟩
  have hK : (KS X (K.S + 4)).eval (Function.update τ (rTS X hX) 1) = kap (K.S + 4) n :=
    KS_eval X _ _ (by rw [Function.update_of_ne (th 0).symm, h0])
  obtain ⟨hrun, -⟩ := HL.hlWrap_run (O := 2 ^ kap (K.S + 4) n) (L := L) (embS X hX) hemb (inpS X) (rTS X hX)
    (KS X (K.S + 4)) (HL.setP K) res op (onS X hX) hT hop' hon hTo hTn hon' hinp τ (fun i => hz _) (hz _) hK rfl
    h hg hpre
  rw [hv] at hrun
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast] at hrun
  rw [size_VB_pow] at hrun
  refine hrun.congr_out ?_
  rw [Function.update_eq_self_iff.2]
  rw [Function.update_of_ne hon'.symm]; exact (hz _).symm

end Prog


/-! ### The final state -/

theorem propB_zero : propB 0 0 0 0 0 0 = 0 := by
  funext i; simp only [propB, Pi.zero_apply]; split_ifs <;> rfl

theorem propB_fill (n d E A u : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (propB 0 0 0 0 0 0) 4 u) 0 n) 1 d) 2 E) 3 A = propB n d E A u 0 := by
  funext i
  simp only [Function.update_apply, propB]
  split_ifs <;> simp_all

theorem fset_final (Θ : FullParams) (X : ℕ) {n : ℕ} (d c : ℕ) (v : RegNode n) (u BN BD ED : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Fin.append (fH Θ n d c v) 0) (prF X 4) u)
        (hrF X (vW 12)) BN) (hrF X (vW 13)) BD) (hrF X (vP 1)) ED) (hrF X (vP 0)) 1) (prF X 0) n) (prF X 1) d)
        (prF X 2) (encE v.E)) (prF X 3) (encA v.A) =
      Fin.append (fH Θ n d c v) (hIn (Fin.append (Pin n d (encE v.E) (encA v.A) u) 0) BN BD 1 ED) := by
  have z : (0 : Fin (NY X) → ℕ) = Fin.append (reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 0) (q11 0 0 0 0)
      (g3 0 0) (p4 0 0 0 0)) (Fin.append (Fin.append (cr 0 0 0 0 0 0 0) (propB 0 0 0 0 0 0))
        (0 : Fin (2 + X) → ℕ)) := by
    rw [hw_zero, p4_zero, q11_zero, g3_zero, cr_zero, propB_zero]; unfold reg; simp only [append_zero']
  rw [z]
  unfold hIn Pin reg
  simp only [prF, hrF, PR, vW, vP, update_append_castAdd, update_append_natAdd]
  rw [propB_fill]
  congr 2
  funext i; fin_cases i <;> rfl


end

end FullParams

end RegularSampling
