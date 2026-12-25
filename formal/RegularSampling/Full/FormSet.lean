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


end

end FullParams

end RegularSampling
