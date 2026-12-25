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


/-! ### Bounds -/

theorem kK_le (K : HL.SetK) {n d m : ℕ} (hd : d ≤ n - 1) (hQ : 0 < n - 1) (hced : 0 < K.ced) (hm : m ≤ n) :
    HL.kK K n d m ≤ K.cen * n + 1 := by
  unfold HL.kK
  apply Nat.div_le_of_le_mul
  have h1 : d * (m - 1) ≤ (n - 1) * n := Nat.mul_le_mul hd (by omega)
  have h2 : K.cen * (d * (m - 1)) ≤ K.cen * ((n - 1) * n) := Nat.mul_le_mul_left _ h1
  have h3 : K.cen * ((n - 1) * n) ≤ K.ced * (n - 1) * (K.cen * n) := by
    have : K.cen * ((n - 1) * n) = 1 * (n - 1) * (K.cen * n) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hced)
  have h4 : K.ced * (n - 1) * (K.cen * n + 1) = K.ced * (n - 1) * (K.cen * n) + K.ced * (n - 1) := by ring
  omega

theorem kap_bounds (c n : ℕ) : n * n < kap c n ∧ n < kap c n ∧ (n + c) ^ 40 < 2 ^ kap c n ∧
    ∀ b k : ℕ, b ≤ n + c → k ≤ (n + c) * (n + c) → (b + 1) * 3 ^ k < 2 ^ kap c n := by
  have e : kap c n = n * n + 2 * ((n + c) * (n + c)) + 40 * (n + c) + 1 := by unfold kap; ring
  refine ⟨by rw [e]; omega, by rw [e]; omega, ?_, fun b k hb hk => ?_⟩
  · have h1 : n + c < 2 ^ (n + c) := Nat.lt_two_pow_self
    have h2 : (n + c) ^ 40 < (2 ^ (n + c)) ^ 40 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [← pow_mul] at h2
    exact h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [e]; omega))
  · have h1 : b + 1 < 2 ^ (n + c + 1) := by
      have : n + c + 1 < 2 ^ (n + c + 1) := Nat.lt_two_pow_self
      omega
    have h2 : 3 ^ k ≤ 2 ^ (2 * ((n + c) * (n + c))) := by
      calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
        _ ≤ 4 ^ ((n + c) * (n + c)) := Nat.pow_le_pow_right (by norm_num) hk
        _ = 2 ^ (2 * ((n + c) * (n + c))) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h3 : (b + 1) * 3 ^ k < 2 ^ (n + c + 1) * 2 ^ (2 * ((n + c) * (n + c))) :=
      Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
    rw [← pow_add] at h3
    exact h3.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [e]; omega))

theorem KS_steps (X c : ℕ) : (KS X c).steps = 31 := rfl

/-- The setup's operation count. -/
def stepsSet (K : HL.SetK) (n : ℕ) : ℕ :=
  4 * (31 + 12 * kap (K.S + 4) n + HL.setSB (n + 1) n (K.cen * n + 1) K.bd + 9 * (40 + 6 + 5) + 40) + 15

/-! ### Head and scratch registers -/

section Head

variable (X : ℕ)

theorem prF_ne_hdF (i : Fin 64) (j : Fin 15) : prF X i ≠ hdF X j :=
  ne_of_val (by rw [prF_val, hdF_val]; have := j.isLt; omega)

theorem hrF_ne_hdF (i : Fin (22 + RM.Comp.PR)) (j : Fin 15) : hrF X i ≠ hdF X j :=
  ne_of_val (by rw [hrF_val, hdF_val]; have := j.isLt; omega)

theorem scF_ne_prF (x : Fin X) (i : Fin 64) : scF X x ≠ prF X i :=
  ne_of_val (by rw [scF_val, prF_val]; have := i.isLt; omega)

theorem scF_ne_hrF (x : Fin X) (i : Fin (22 + RM.Comp.PR)) : scF X x ≠ hrF X i :=
  ne_of_val (by rw [scF_val, hrF_val]; have := i.isLt; have hPR : RM.Comp.PR = 22 := rfl; omega)

/-- The inputs read by the setup program and empty scratch registers. -/
structure HeadOK (n d E A t : ℕ) (τ : Fin (NF X) → ℕ) : Prop where
  h0 : τ (hdF X 0) = n
  h1 : τ (hdF X 1) = d
  h2 : τ (hdF X 2) = E
  h3 : τ (hdF X 3) = A
  h14 : τ (hdF X 14) = t
  hz : ∀ x, τ (scF X x) = 0

theorem HeadOK.update {n d E A t : ℕ} {τ : Fin (NF X) → ℕ} (h : HeadOK X n d E A t τ) (r : Fin (NF X))
    (hr : ∀ j, r ≠ hdF X j) (hs : ∀ x, scF X x ≠ r) (w : ℕ) : HeadOK X n d E A t (Function.update τ r w) :=
  ⟨by rw [Function.update_of_ne (hr 0).symm]; exact h.h0, by rw [Function.update_of_ne (hr 1).symm]; exact h.h1,
    by rw [Function.update_of_ne (hr 2).symm]; exact h.h2, by rw [Function.update_of_ne (hr 3).symm]; exact h.h3,
    by rw [Function.update_of_ne (hr 14).symm]; exact h.h14, fun x => by rw [Function.update_of_ne (hs x)]; exact h.hz x⟩

/-- The setup program's initial state. -/
def sigS (n d E A t : ℕ) : HL.St 40 6 :=
  ⟨fun x => if x = 32 then (n : ℤ) else if x = 33 then (d : ℤ) else if x = 34 then (E : ℤ) else if x = 35 then (A : ℤ)
    else if x = 37 then (t : ℤ) else 0, fun _ _ => 0⟩

theorem initSt_head {n d E A t : ℕ} {τ : Fin (NF X) → ℕ} (h : HeadOK X n d E A t τ) :
    HL.initSt (b := 6) (inpS X) τ = sigS n d E A t := by
  unfold HL.initSt sigS
  congr 1
  funext x
  simp only [HL.srcV, inpS]
  split_ifs <;> simp [h.h0, h.h1, h.h2, h.h3, h.h14]

end Head


/-! ### The setup's run -/

theorem msz_upd_lt {N : ℕ} {τ : Fin N → ℕ} {W κ w : ℕ} (hτ : msz τ ≤ W) (hκ : κ ≤ W) (hw : w < 2 ^ κ)
    (r : Fin N) : msz (Function.update τ r w) ≤ W :=
  (RM.msz_update_le τ r w).trans (max_le hτ ((Nat.size_le.2 hw).trans hκ))

theorem setSB_mono {L n k k' bd : ℕ} (h : k ≤ k') : HL.setSB L n k bd ≤ HL.setSB L n k' bd := by
  unfold HL.setSB; omega

theorem kap_arith (c n k cen : ℕ) (hk : k ≤ cen * n + 1) (hcen : cen ≤ c) (hc : 1 ≤ c) :
    k ≤ (n + c) * (n + c) ∧ n + 3 ≤ kap c n ∧ 2 * n * n < kap c n ∧ kap c n ≤ (kap c n + 2) * (n + 1 + 1) + 1 ∧
      n * n + 3 ≤ (kap c n + 2) * (n + 1 + 1) + 1 := by
  have e : kap c n = n * n + 2 * ((n + c) * (n + c)) + 40 * (n + c) + 1 := by unfold kap; ring
  have h1 : cen * n ≤ c * n := Nat.mul_le_mul_right _ hcen
  have h2 : c * n + 1 ≤ (n + c) * (n + c) := by nlinarith
  refine ⟨by omega, by rw [e]; nlinarith, by rw [e]; nlinarith, by nlinarith, ?_⟩
  have : n * n + 3 ≤ kap c n + 3 := by rw [e]; omega
  nlinarith

theorem sigS_good {n d E A t O : ℕ} (L : ℕ) (hn : n < O) (hd : d < O) (hE : E < O) (hA : A < O) (ht : t < O) :
    HL.Good O L (sigS n d E A t) := by
  refine ⟨fun x => ?_, fun _ _ => ?_, fun _ _ _ => rfl⟩
  · simp only [sigS]
    split_ifs
    all_goals first | exact HL.abs_natCast_lt (by assumption) | (simp; omega)
  · show |(0 : ℤ)| < O
    simp; omega

theorem msz_fH0 (Θ : FullParams) (X : ℕ) {n : ℕ} (d c : ℕ) (v : RegNode n) (hd : d ≤ n) (hc : c ≤ 1) :
    msz (Fin.append (fH Θ n d c v) (0 : Fin (NY X) → ℕ)) ≤ n * n + 3 := by
  have h1 := msz_append_le (fH Θ n d c v) (0 : Fin (NY X) → ℕ)
  rw [msz_zero_fn] at h1
  have h2 := msz_fH Θ d c v hd hc
  omega

/-- **The setup's run** at a formula node. -/
theorem fset_run (Θ : FullParams) (hΘ : Θ.Supported) (X : ℕ) (hX : 64 ≤ X) {n d : ℕ} (h2 : 2 * d ≤ n - 1)
    (hne : (regAdj n d).Nonempty) {c : ℕ} (hc : c ≤ 1) {v : RegNode n}
    (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    (hform : (Θ.nodeType d v).isFormula = true) (h : v.residual.Nonempty) :
    LS.Run (fSetL X hX Θ.setK) (Fin.append (fH Θ n d c v) 0)
      (Fin.append (fH Θ n d c v)
        (hIn (Fin.append (Pin n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h)) 0)
          (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)).num.toNat
          (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)).den (slack v).num.toNat (slack v).den))
      (stepsSet Θ.setK n) ((kap (Θ.setK.S + 4) n + 2) * (n + 1 + 1) + 1) := by
  obtain ⟨-, hm4, -⟩ := Θ.formula_node_facts hΘ h2 hne hvis hform
  have h' := h
  obtain ⟨j0, hj0⟩ := h'
  obtain ⟨hQ, hP, hR, -, -⟩ := Θ.formula_pos v hΘ h2 hform hj0
  have hd : d ≤ n - 1 := by omega
  have hmS : HL.mS n (encE v.E) = v.m := mS_enc v
  have hmn : v.m ≤ n := by unfold RegNode.m; exact (Finset.card_le_univ _).trans (by simp)
  have hYle : ∀ q < HL.mS n (encE v.E), HL.yS n d (encE v.E) (encA v.A) q ≤ HL.mS n (encE v.E) - 1 := by
    intro q hq
    rw [hmS] at hq ⊢
    have e := yS_enc v (d := d) ⟨q, hq⟩
    simp only at e
    rw [e]
    obtain ⟨-, -, -, -, h5⟩ := Θ.formula_pos v hΘ h2 hform (ep_mem v ⟨q, hq⟩)
    omega
  have hpos : tyCode (Θ.nodeType d v) = 4 → ∀ q < HL.mS n (encE v.E),
      0 < (HL.scK Θ.setK n d (HL.mS n (encE v.E)) (HL.yS n d (encE v.E) (encA v.A) q)).2 := by
    intro _ q hq
    rw [hmS] at hq ⊢
    have e := yS_enc v (d := d) ⟨q, hq⟩
    simp only at e
    rw [e, scK_eq Θ (by omega)]
    obtain ⟨-, -, -, h4, h5⟩ := Θ.formula_pos v hΘ h2 hform (ep_mem v ⟨q, hq⟩)
    exact Θ.scN_pos n d v.m (by linarith [hΘ.1.K_ge]) hQ hP h4 h5
  -- bounds
  have hbnS : Θ.setK.bn ≤ Θ.setK.S := by simp only [HL.SetK.S]; omega
  have hbdS : Θ.setK.bd ≤ Θ.setK.S := by simp only [HL.SetK.S]; omega
  have hcenS : Θ.setK.cen ≤ Θ.setK.S + 4 := by simp only [HL.SetK.S]; omega
  have hkK : HL.kK Θ.setK n d (HL.mS n (encE v.E)) ≤ Θ.setK.cen * n + 1 :=
    kK_le _ hd hQ (qd_pos _) (by rw [hmS]; exact hmn)
  obtain ⟨a1, a2, a3, a4, a5⟩ := kap_arith (Θ.setK.S + 4) n _ _ hkK hcenS (by omega)
  obtain ⟨b1, b2, b3, b4⟩ := kap_bounds (Θ.setK.S + 4) n
  have hT := b4 Θ.setK.bn _ (by omega) a1
  have hE : encE v.E < 2 ^ n := encE_lt v.E
  have hA : encA v.A < 2 ^ (n * n) := encA_lt v.A
  have hpn : 2 ^ n < 2 ^ kap (Θ.setK.S + 4) n := Nat.pow_lt_pow_right (by norm_num) b2
  have hnn : 2 ^ (n * n) < 2 ^ kap (Θ.setK.S + 4) n := Nat.pow_lt_pow_right (by norm_num) b1
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hκκ : kap (Θ.setK.S + 4) n < 2 ^ kap (Θ.setK.S + 4) n := Nat.lt_two_pow_self
  have hZ40 : n + (Θ.setK.S + 4) ≤ (n + (Θ.setK.S + 4)) ^ 40 := Nat.le_self_pow (by norm_num) _
  have B : HL.ParseOK n d (encE v.E) (encA v.A) 0 (2 ^ kap (Θ.setK.S + 4) n) (n + 1) :=
    ⟨by omega, by omega, hpn, by omega, by omega, by positivity, by omega⟩
  have hHT := HL.setP_HT Θ.setK B (Z := n + (Θ.setK.S + 4)) (by omega) b3 hT (qd_pos _) (by rw [hmS]; omega) hQ hd
    (qd_pos _) hYle hpos
  have ht5 : tyCode (Θ.nodeType d v) ≤ 5 := by cases Θ.nodeType d v <;> simp [tyCode]
  have hg : HL.Good (2 ^ kap (Θ.setK.S + 4) n) (n + 1)
      (sigS n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v))) :=
    sigS_good _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpre : HL.SIn n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v))
      (sigS n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v))) := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨-, ⟨p25, p12, p13, p14⟩, -⟩ := hHT _ hg hpre
  have vU := uS_eq Θ v hΘ h2 hform h
  obtain ⟨vBN, vBD⟩ := btilde_num_den Θ v hΘ h2 hform h _ _ vU
  obtain ⟨vsn, vsd⟩ := slack_num_den v (by omega)
  -- the initial state
  have H0 : HeadOK X n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) (Fin.append (fH Θ n d c v) 0) :=
    ⟨by simp only [hdF, Fin.append_left]; rfl, by simp only [hdF, Fin.append_left]; rfl,
      by simp only [hdF, Fin.append_left]; rfl, by simp only [hdF, Fin.append_left]; rfl,
      by simp only [hdF, Fin.append_left]; rfl, fun x => by simp [scF]⟩
  have hW0 : msz (Fin.append (fH Θ n d c v) (0 : Fin (NY X) → ℕ)) ≤ (kap (Θ.setK.S + 4) n + 2) * (n + 1 + 1) + 1 :=
    (msz_fH0 Θ X d c v (by omega) hc).trans a5
  -- values
  have htS3 : HL.tS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) ≤
      3 ^ HL.kK Θ.setK n d (HL.mS n (encE v.E)) := by
    unfold HL.tS; split_ifs
    · exact le_rfl
    · exact Nat.one_le_pow _ _ (by norm_num)
  have wBN : Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) /
      HL.gS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) < 2 ^ kap (Θ.setK.S + 4) n := by
    have := Nat.mul_le_mul (show Θ.setK.bn ≤ Θ.setK.bn + 1 by omega) htS3
    exact (Nat.div_le_self _ _).trans_lt (this.trans_lt hT)
  have wBD : Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) <
      2 ^ kap (Θ.setK.S + 4) n := (Nat.div_le_self _ _).trans_lt (by omega)
  have wED : 2 * HL.mS n (encE v.E) * HL.mS n (encE v.E) < 2 ^ kap (Θ.setK.S + 4) n := by
    rw [hmS]
    have : 2 * v.m * v.m ≤ 2 * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left _ hmn) hmn
    omega
  -- the four outputs
  have run1 := wSet_run X hX Θ.setK 25 (prF X 4) (fun x => scF_ne_prF X x 4) _ H0.h0 H0.hz hHT
    (by rw [initSt_head X H0]; exact hg) (by rw [initSt_head X H0]; exact hpre)
    (v := ((RegNode.exposed (Θ.rule d) v h : Fin n) : ℕ)) (by rw [initSt_head X H0, p25, vU])
  have H1 := H0.update X (prF X 4) (prF_ne_hdF X 4) (fun x => scF_ne_prF X x 4)
    ((RegNode.exposed (Θ.rule d) v h : Fin n) : ℕ)
  have hW1 := msz_upd_lt (w := ((RegNode.exposed (Θ.rule d) v h : Fin n) : ℕ)) hW0 a4
    (by have := (RegNode.exposed (Θ.rule d) v h).2; omega) (prF X 4)
  have run2 := wSet_run X hX Θ.setK 12 (hrF X (vW 12)) (fun x => scF_ne_hrF X x _) _ H1.h0 H1.hz hHT
    (by rw [initSt_head X H1]; exact hg) (by rw [initSt_head X H1]; exact hpre) (by rw [initSt_head X H1, p12])
  have H2 := H1.update X (hrF X (vW 12)) (hrF_ne_hdF X _) (fun x => scF_ne_hrF X x _)
    (Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) /
      HL.gS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)))
  have hW2 := msz_upd_lt hW1 a4 wBN (hrF X (vW 12))
  have run3 := wSet_run X hX Θ.setK 13 (hrF X (vW 13)) (fun x => scF_ne_hrF X x _) _ H2.h0 H2.hz hHT
    (by rw [initSt_head X H2]; exact hg) (by rw [initSt_head X H2]; exact hpre) (by rw [initSt_head X H2, p13])
  have H3 := H2.update X (hrF X (vW 13)) (hrF_ne_hdF X _) (fun x => scF_ne_hrF X x _)
    (Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)))
  have hW3 := msz_upd_lt hW2 a4 wBD (hrF X (vW 13))
  have run4 := wSet_run X hX Θ.setK 14 (hrF X (vP 1)) (fun x => scF_ne_hrF X x _) _ H3.h0 H3.hz hHT
    (by rw [initSt_head X H3]; exact hg) (by rw [initSt_head X H3]; exact hpre) (by rw [initSt_head X H3, p14])
  have H4 := H3.update X (hrF X (vP 1)) (hrF_ne_hdF X _) (fun x => scF_ne_hrF X x _)
    (2 * HL.mS n (encE v.E) * HL.mS n (encE v.E))
  have hW4 := msz_upd_lt hW3 a4 wED (hrF X (vP 1))
  -- `en := 1` and the copies
  have run5 := LS.Run.assign (hrF X (vP 0)) (.const 1) hW4
  have H5 := H4.update X (hrF X (vP 0)) (hrF_ne_hdF X _) (fun x => scF_ne_hrF X x _) 1
  have hW5 := msz_upd_lt (w := 1) hW4 a4 (Nat.one_lt_two_pow (by omega)) (hrF X (vP 0))
  have run6 := LS.Run.assign (prF X 0) (.var (hdF X 0)) hW5
  simp only [RM.LE.eval] at run6
  rw [H5.h0] at run6
  have H6 := H5.update X (prF X 0) (prF_ne_hdF X 0) (fun x => scF_ne_prF X x 0) n
  have hW6 := msz_upd_lt (w := n) hW5 a4 (hn2.trans hpn) (prF X 0)
  have run7 := LS.Run.assign (prF X 1) (.var (hdF X 1)) hW6
  simp only [RM.LE.eval] at run7
  rw [H6.h1] at run7
  have H7 := H6.update X (prF X 1) (prF_ne_hdF X 1) (fun x => scF_ne_prF X x 1) d
  have hW7 := msz_upd_lt hW6 a4 (show d < 2 ^ kap (Θ.setK.S + 4) n by omega) (prF X 1)
  have run8 := LS.Run.assign (prF X 2) (.var (hdF X 2)) hW7
  simp only [RM.LE.eval] at run8
  rw [H7.h2] at run8
  have H8 := H7.update X (prF X 2) (prF_ne_hdF X 2) (fun x => scF_ne_prF X x 2) (encE v.E)
  have hW8 := msz_upd_lt hW7 a4 (show encE v.E < 2 ^ kap (Θ.setK.S + 4) n by omega) (prF X 2)
  have run9 := LS.Run.assign (prF X 3) (.var (hdF X 3)) hW8
  simp only [RM.LE.eval] at run9
  rw [H8.h3] at run9
  have m1 := run1.mono le_rfl (max_le hW0 le_rfl)
  have m2 := run2.mono le_rfl (max_le hW1 le_rfl)
  have m3 := run3.mono le_rfl (max_le hW2 le_rfl)
  have m4 := run4.mono le_rfl (max_le hW3 le_rfl)
  have all := m1.seq (m2.seq (m3.seq (m4.seq (run5.seq (run6.seq (run7.seq (run8.seq run9)))))))
  refine (all.mono ?_ le_rfl).congr_out ?_
  · have hS := setSB_mono (L := n + 1) (n := n) (bd := Θ.setK.bd) hkK
    simp only [RM.LE.steps, KS_steps]
    unfold stepsSet
    omega
  · rw [vBN, vBD, vsn, vsd, ← hmS]
    exact fset_final Θ X d c v _ _ _ _

/-! ### The setup's specification -/

theorem fset_bounds (K : HL.SetK) (n : ℕ) :
    stepsSet K n ≤ 200000 * ((K.S + 5) * (n + 1)) ^ 3 ∧
      (kap (K.S + 4) n + 2) * (n + 1 + 1) + 1 ≤ 200000 * ((K.S + 5) * (n + 1)) ^ 3 := by
  have hcen : K.cen ≤ K.S := by simp only [HL.SetK.S]; omega
  have hbd : K.bd ≤ K.S := by simp only [HL.SetK.S]; omega
  obtain ⟨P, hP⟩ : ∃ P, P = (K.S + 5) * (n + 1) := ⟨_, rfl⟩
  rw [← hP]
  have hP1 : n + (K.S + 4) + 1 ≤ P := by rw [hP]; nlinarith
  have hcP : K.cen ≤ P := by omega
  have hbP : K.bd ≤ P := by omega
  have hnP : n + 1 ≤ P := by omega
  have hk : kap (K.S + 4) n ≤ 44 * (P * P) := by
    unfold kap
    have h1 : n * n ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (n + (K.S + 4)) * (n + (K.S + 4)) ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
    have h3 : n + (K.S + 4) ≤ P * P := le_trans (by omega) (Nat.le_mul_self P)
    nlinarith
  have hcn : K.cen * n ≤ P * P := Nat.mul_le_mul hcP (by omega)
  have hP2 : P ≤ P * P := Nat.le_mul_self P
  have hP3 : P * P ≤ P ^ 3 := by nlinarith
  unfold stepsSet HL.setSB
  constructor
  · nlinarith
  · nlinarith

/-- **The formula part's setup meets its specification.** -/
theorem setup_part_proof (Θ : FullParams) (hΘ : Θ.Supported) :
    ∃ X₀, ∀ X ≥ X₀, ∃ (fSet : LS (NF X)) (P : Polynomial ℕ), SetupSpec Θ X fSet P := by
  refine ⟨64, fun X hX => ⟨fSetL X hX Θ.setK,
    Polynomial.C (200000 * (Θ.setK.S + 5) ^ 3) * (Polynomial.X + 1) ^ 3, ?_⟩⟩
  intro n d h2 hne c hc v hvis hform hU h
  have hev : (Polynomial.C (200000 * (Θ.setK.S + 5) ^ 3) * (Polynomial.X + 1) ^ 3 : Polynomial ℕ).eval n =
      200000 * ((Θ.setK.S + 5) * (n + 1)) ^ 3 := by
    simp; ring
  rw [hev]
  obtain ⟨s1, s2⟩ := fset_bounds Θ.setK n
  exact (fset_run Θ hΘ X hX h2 hne hc hvis hform h).mono s1 s2


end

end FullParams

end RegularSampling
