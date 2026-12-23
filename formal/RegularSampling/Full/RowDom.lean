/-
  Row-exposure domination (full_proof.md IV.2), generic part: the completions of a node split by the row of a
  residual vertex, and a row-by-row iteration of a one-row bound (`row_iter`). Used by KFOLD-λ and JOINT-λ.
-/
import RegularSampling.Full.CondBern
import RegularSampling.Full.Queue
import RegularSampling.Graph.NbhdSymm
import RegularSampling.Analysis.NearReg

namespace RegularSampling

namespace RowDom

open Finset RegNode

variable {n : ℕ}

/-! ### Splitting the completions by one row -/

/-- The decided row of `u` at a node. -/
def rowOf (c : RegNode n) (u : Fin n) : Finset (Fin n) := univ.filter fun i => c.A u i = true

theorem mem_completions {d : ℕ} {c : RegNode n} {G : Fin n → Fin n → Bool} :
    G ∈ c.completions d ↔ G ∈ regAdj n d ∧ ∀ i j, (i ∈ c.E ∨ j ∈ c.E) → G i j = c.A i j := by
  classical
  simp [completions]

/-- In every completion of `c`, the row of an exposed vertex is its decided row. -/
theorem nbhd_of_mem {d : ℕ} {c : RegNode n} {u : Fin n} (hu : u ∈ c.E) {G : Fin n → Fin n → Bool}
    (hG : G ∈ c.completions d) : nbhd G u = rowOf c u := by
  ext i
  simp only [nbhd, rowOf, mem_filter, mem_univ, true_and]
  rw [(mem_completions.1 hG).2 u i (Or.inl hu)]

theorem expose_injOn {w : RegNode n} {u : Fin n} (hu : u ∈ w.residual) (d : ℕ) :
    Set.InjOn (w.expose u) (w.nbhds d u) := by
  intro S hS S' hS' he
  have hsub : ∀ T ∈ w.nbhds d u, T ⊆ w.residual.erase u := fun T hT =>
    (mem_powersetCard.1 hT).1.trans (filter_subset _ _)
  ext j
  by_cases hj : j ∈ w.residual.erase u
  · have hjE : j ∉ w.E := by simpa [RegNode.residual] using (mem_erase.1 hj).2
    have hju : j ≠ u := (mem_erase.1 hj).1
    have := congrArg (fun c : RegNode n => c.A u j) he
    rw [expose_A_u hjE hju, expose_A_u hjE hju] at this
    simpa using this
  · exact ⟨fun h => absurd (hsub S hS h) hj, fun h => absurd (hsub S' hS' h) hj⟩

/-- **Split by the row of `u`**: a sum over the completions of `w` is the sum over the candidate neighbourhoods `S`
of `u` of the sums over the completions of `w.expose u S`. -/
theorem sum_split (d : ℕ) {w : RegNode n} {u : Fin n} (hu : u ∈ w.residual)
    (F : (Fin n → Fin n → Bool) → ℝ) :
    ∑ G ∈ w.completions d, F G = ∑ S ∈ w.nbhds d u, ∑ G ∈ (w.expose u S).completions d, F G := by
  classical
  have hres : w.residual.Nonempty := ⟨u, hu⟩
  obtain ⟨hdisj, hcov⟩ := completions_partition d (fun _ => some u) w hres
  have hex : exposed (fun _ => some u) w hres = u := by simp [exposed, hu]
  have hch : children d (fun _ => some u) w = (w.nbhds d u).image (w.expose u) := by
    unfold children; simp only [hres, ↓reduceDIte, hex]
  rw [hcov, sum_biUnion (fun c₁ h₁ c₂ h₂ hne => hdisj c₁ h₁ c₂ h₂ hne), hch,
    sum_image (fun S hS S' hS' he => expose_injOn hu d hS hS' he)]

/-- One-row form: the sum over completions of a function of `u`'s row. -/
theorem sum_row (d : ℕ) {w : RegNode n} {u : Fin n} (hu : u ∈ w.residual) (f : Finset (Fin n) → ℝ) :
    ∑ G ∈ w.completions d, f (nbhd G u) =
      ∑ S ∈ w.nbhds d u, f (rowOf (w.expose u S) u) * ((w.expose u S).completions d).card := by
  rw [sum_split d hu]
  refine sum_congr rfl fun S _ => ?_
  have huE : u ∈ (w.expose u S).E := by rw [expose_E]; exact mem_insert_self _ _
  rw [sum_congr rfl fun G hG => by rw [nbhd_of_mem huE hG], sum_const, nsmul_eq_mul, mul_comm]

/-! ### Iterating a one-row bound -/

/-- **Row-by-row iteration.** Let `P L w` be an invariant of nodes `w` with the rows `L` still to expose, preserved
by exposing the next row, and suppose every one-row expectation is bounded:
`Σ_{G ∈ compl(w)} f_u(N_G(u)) ≤ b_u N(w)` whenever `P (u :: L) w`. Then
`Σ_{G ∈ compl(w)} Π_{u ∈ L} f_u(N_G(u)) ≤ (Π_{u ∈ L} b_u) N(w)` whenever `P L w`. -/
theorem row_iter (d : ℕ) (P : List (Fin n) → RegNode n → Prop) (f : Fin n → Finset (Fin n) → ℝ) (b : Fin n → ℝ)
    (hf : ∀ u N, 0 ≤ f u N) (hb : ∀ u, 0 ≤ b u)
    (hmem : ∀ u L w, P (u :: L) w → u ∈ w.residual)
    (hstep : ∀ u L w, P (u :: L) w →
      ∑ G ∈ w.completions d, f u (nbhd G u) ≤ b u * (w.completions d).card)
    (hpres : ∀ u L w S, P (u :: L) w → S ∈ w.nbhds d u → P L (w.expose u S)) :
    ∀ (L : List (Fin n)) (w : RegNode n), P L w →
      ∑ G ∈ w.completions d, (L.map fun u => f u (nbhd G u)).prod ≤ (L.map b).prod * (w.completions d).card := by
  intro L
  induction L with
  | nil => intro w _; simp
  | cons u L ih =>
    intro w hP
    have hu : u ∈ w.residual := hmem u L w hP
    have hB : 0 ≤ (L.map b).prod := List.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact hb y
    simp only [List.map_cons, List.prod_cons]
    rw [sum_split d hu]
    have huE : ∀ S, u ∈ (w.expose u S).E := fun S => by rw [expose_E]; exact mem_insert_self _ _
    calc ∑ S ∈ w.nbhds d u, ∑ G ∈ (w.expose u S).completions d,
          f u (nbhd G u) * (L.map fun x => f x (nbhd G x)).prod
        = ∑ S ∈ w.nbhds d u, f u (rowOf (w.expose u S) u) *
            ∑ G ∈ (w.expose u S).completions d, (L.map fun x => f x (nbhd G x)).prod := by
          refine sum_congr rfl fun S _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun G hG => by rw [nbhd_of_mem (huE S) hG]
      _ ≤ ∑ S ∈ w.nbhds d u, f u (rowOf (w.expose u S) u) *
            ((L.map b).prod * ((w.expose u S).completions d).card) :=
          sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (ih _ (hpres u L w S hP hS)) (hf _ _)
      _ = (L.map b).prod * ∑ G ∈ w.completions d, f u (nbhd G u) := by
          rw [sum_row d hu, mul_sum]
          exact sum_congr rfl fun S _ => by ring
      _ ≤ (L.map b).prod * (b u * (w.completions d).card) :=
          mul_le_mul_of_nonneg_left (hstep u L w hP) hB
      _ = b u * (L.map b).prod * (w.completions d).card := by ring

theorem consistent_expose {d : ℕ} {w : RegNode n} (hw : w.Consistent d) {u : Fin n} (hu : u ∈ w.residual)
    {S : Finset (Fin n)} (hS : S ∈ w.nbhds d u) : (w.expose u S).Consistent d := by
  have hres : w.residual.Nonempty := ⟨u, hu⟩
  have hex : exposed (fun _ => some u) w hres = u := by simp [exposed, hu]
  refine consistent_child d (fun _ => some u) w hw _ ?_
  unfold children; simp only [hres, ↓reduceDIte, hex]
  exact mem_image_of_mem _ hS

/-! ### Restriction to a set of exposed vertices -/

/-- The node of `G` with exposed set `E`: the entries of `G` on pairs meeting `E`. -/
def restrictNode (G : Fin n → Fin n → Bool) (E : Finset (Fin n)) : RegNode n :=
  ⟨E, fun i j => if i ∈ E ∨ j ∈ E then G i j else false⟩

theorem mem_completions_restrict {d : ℕ} {G G' : Fin n → Fin n → Bool} {E : Finset (Fin n)} :
    G' ∈ (restrictNode G E).completions d ↔ G' ∈ regAdj n d ∧ restrictNode G' E = restrictNode G E := by
  rw [mem_completions]
  constructor
  · rintro ⟨hG', h⟩
    refine ⟨hG', ?_⟩
    simp only [restrictNode, RegNode.mk.injEq, true_and]
    funext i j
    by_cases hij : i ∈ E ∨ j ∈ E
    · have := h i j hij; simp only [restrictNode, hij, ↓reduceIte] at this; simp [hij, this]
    · simp [hij]
  · rintro ⟨hG', h⟩
    refine ⟨hG', fun i j hij => ?_⟩
    have := congrArg (fun c : RegNode n => c.A i j) h
    have hij' : i ∈ E ∨ j ∈ E := hij
    simp only [restrictNode, hij', ↓reduceIte] at this
    show G' i j = if i ∈ E ∨ j ∈ E then G i j else false
    simp only [hij', ↓reduceIte]; exact this

theorem restrict_consistent {d : ℕ} {G : Fin n → Fin n → Bool} (hG : G ∈ regAdj n d) (E : Finset (Fin n)) :
    (restrictNode G E).Consistent d := by
  classical
  have hG' : IsRegAdj n d G := by simpa [regAdj] using hG
  obtain ⟨hs, hdg, hdeg⟩ := hG'
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i hi => ?_, fun j _ => ?_⟩
  · have h' : j ∈ E ∨ i ∈ E := hij.symm
    have hij' : i ∈ E ∨ j ∈ E := hij
    show (if i ∈ E ∨ j ∈ E then G i j else false) = if j ∈ E ∨ i ∈ E then G j i else false
    simp only [hij', h', ↓reduceIte]; exact hs i j
  · simp [restrictNode, hdg]
  · rw [← hdeg i]
    congr 1; ext j; simp [restrictNode, show i ∈ E from hi]
  · calc ((E.filter fun i => (restrictNode G E).A i j = true)).card
        ≤ (univ.filter fun i => G j i = true).card := by
          refine card_le_card fun i hi => ?_
          rw [mem_filter] at hi
          obtain ⟨hiE, hA⟩ := hi
          have : (if i ∈ E ∨ j ∈ E then G i j else false) = true := hA
          simp only [hiE, true_or, ↓reduceIte] at this
          rw [mem_filter]; exact ⟨mem_univ _, by rw [hs]; exact this⟩
      _ = d := hdeg j

/-- **Decomposition by the stage node.** A sum over the d-regular graphs is the sum, over the restrictions to `E`,
of the sums over their completions. -/
theorem sum_regAdj_restrict (d : ℕ) (E : Finset (Fin n)) (F : (Fin n → Fin n → Bool) → ℝ) :
    ∑ G ∈ regAdj n d, F G =
      ∑ v ∈ (regAdj n d).image (restrictNode · E), ∑ G ∈ v.completions d, F G := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun G => restrictNode G E) (t := (regAdj n d).image (restrictNode · E))
    (fun G hG => mem_image_of_mem _ hG)]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨G₀, -, rfl⟩ := mem_image.1 hv
  refine sum_congr ?_ fun _ _ => rfl
  ext G; rw [mem_filter, mem_completions_restrict]

/-! ### Parity of the residual degree sum -/

/-- Handshake on a set: `Σ_{e ∈ E} #{j ∈ E : H e j}` is even for symmetric loopless `H`. -/
theorem even_sum_card (E : Finset (Fin n)) (H : Fin n → Fin n → Bool) (hs : ∀ i j, i ∈ E → j ∈ E → H i j = H j i)
    (hd : ∀ i ∈ E, H i i = false) : Even (∑ e ∈ E, (E.filter fun j => H e j = true).card) := by
  classical
  have hsum : ∑ e ∈ E, (E.filter fun j => H e j = true).card =
      ((E ×ˢ E).filter fun p => H p.1 p.2 = true).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun e _ => by rw [card_filter]
  rw [hsum, ← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p _ => by simp; decide) (fun p hp _ => ?_)
    (fun p hp => ?_) (fun p _ => rfl)
  · intro h
    simp only [mem_filter, mem_product] at hp
    have : p.1 = p.2 := (Prod.ext_iff.1 h).1.symm
    have := hd p.1 hp.1.1
    rw [‹p.1 = p.2›] at this
    rw [‹p.1 = p.2›] at hp; rw [this] at hp; simp at hp
  · simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← hs _ _ hp.1.1 hp.1.2]; exact hp.2⟩

/-! ### The product law -/

/-- Expectation under the product law: independent `Bernoulli(p_i)` over `i ∈ C`. -/
noncomputable def prodE (C : Finset (Fin n)) (p : Fin n → ℝ) (g : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S ∈ C.powerset, g S * ∏ i ∈ C, if i ∈ S then p i else 1 - p i

theorem weight_nonneg {C : Finset (Fin n)} {p : Fin n → ℝ} (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    (S : Finset (Fin n)) : 0 ≤ ∏ i ∈ C, if i ∈ S then p i else 1 - p i :=
  prod_nonneg fun i hi => by split_ifs <;> linarith [hp i hi]

theorem prodE_mono {C : Finset (Fin n)} {p : Fin n → ℝ} (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    {g g' : Finset (Fin n) → ℝ} (hg : ∀ S ⊆ C, g S ≤ g' S) : prodE C p g ≤ prodE C p g' :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (hg S (mem_powerset.1 hS)) (weight_nonneg hp S)

theorem prodE_add (C : Finset (Fin n)) (p : Fin n → ℝ) (g g' : Finset (Fin n) → ℝ) :
    prodE C p (fun S => g S + g' S) = prodE C p g + prodE C p g' := by
  unfold prodE; rw [← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring

theorem prodE_smul (C : Finset (Fin n)) (p : Fin n → ℝ) (a : ℝ) (g : Finset (Fin n) → ℝ) :
    prodE C p (fun S => a * g S) = a * prodE C p g := by
  unfold prodE; rw [mul_sum]; exact sum_congr rfl fun S _ => by ring

/-- The MGF of a weighted count under the product law. -/
theorem prodE_exp (C : Finset (Fin n)) (p c : Fin n → ℝ) :
    prodE C p (fun S => Real.exp (∑ i ∈ S, c i)) = ∏ i ∈ C, (1 - p i + p i * Real.exp (c i)) := by
  classical
  have h := prod_add (fun i => p i * Real.exp (c i)) (fun i => 1 - p i) C
  rw [show (∏ i ∈ C, (1 - p i + p i * Real.exp (c i))) = ∏ i ∈ C, (p i * Real.exp (c i) + (1 - p i)) from
    prod_congr rfl fun i _ => by ring, h]
  unfold prodE
  refine sum_congr rfl fun S hS => ?_
  have hSC := mem_powerset.1 hS
  beta_reduce
  rw [prod_ite, Real.exp_sum, prod_mul_distrib]
  have h1 : C.filter (fun i => i ∈ S) = S := by
    ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSC h, h⟩⟩
  have h2 : C.filter (fun i => i ∉ S) = C \ S := by ext i; simp
  rw [h1, h2]; ring

theorem prodE_exp_le {C : Finset (Fin n)} {p : Fin n → ℝ} (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1) (c : Fin n → ℝ) :
    prodE C p (fun S => Real.exp (∑ i ∈ S, c i)) ≤ Real.exp (∑ i ∈ C, p i * (Real.exp (c i) - 1)) := by
  rw [prodE_exp, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · nlinarith [hp i hi, Real.exp_pos (c i)]
  · have := Real.add_one_le_exp (p i * (Real.exp (c i) - 1)); linarith

/-! ### The logistic function -/

theorem logistic_pos (x : ℝ) : 0 < IM.logistic x := by
  unfold IM.logistic; positivity

theorem logistic_lt_one (x : ℝ) : IM.logistic x < 1 := by
  unfold IM.logistic
  rw [div_lt_one (by positivity)]; linarith

/-! ### The one-row bound from RD -/

/-- The decided neighbours of `u` among the exposed vertices. -/
def eRow (w : RegNode n) (u : Fin n) : Finset (Fin n) := w.E.filter fun i => w.A u i = true

theorem rowOf_expose {w : RegNode n} {u : Fin n} {S : Finset (Fin n)} (hu : u ∈ w.residual)
    (hS : S ⊆ w.residual.erase u) : rowOf (w.expose u S) u = S ∪ eRow w u := by
  have huE : u ∉ w.E := by simpa [RegNode.residual] using hu
  ext i
  simp only [rowOf, eRow, mem_filter, mem_univ, true_and, mem_union]
  by_cases hiE : i ∈ w.E
  · have hiS : i ∉ S := fun h => by
      have := (mem_erase.1 (hS h)).2; simp [RegNode.residual, hiE] at this
    have hiu : i ≠ u := fun h => huE (h ▸ hiE)
    simp [expose, hiE, hiS, hiu]
  · by_cases hiu : i = u
    · subst hiu; simp [expose_A_uu, hiE]
      intro h; have := (mem_erase.1 (hS h)).1; exact this rfl
    · rw [expose_A_u hiE hiu]; simp [hiE]

/-- **The one-row bound.** If `N(w.expose u S) ≤ K P_prod(S) N(w)` for every candidate neighbourhood (RD), then
`Σ_{G ∈ compl(w)} f(N_G(u)) ≤ K E_prod[f(S ∪ eRow)] N(w)` for `f ≥ 0`, the product law being over all subsets of the
candidates. -/
theorem one_row {d : ℕ} {w : RegNode n} {u : Fin n} (hu : u ∈ w.residual) (K : ℝ) (hK : 0 ≤ K)
    (hrd : ∀ E ⊆ w.nbhds d u, ∑ S ∈ E, (((w.expose u S).completions d).card : ℝ) ≤
      K * FullParams.prodLaw d w u E * (w.completions d).card)
    (f : Finset (Fin n) → ℝ) (hf : ∀ N, 0 ≤ f N) :
    ∑ G ∈ w.completions d, f (nbhd G u) ≤
      K * prodE (w.cands d u) (FullParams.pEdge d w u) (fun S => f (S ∪ eRow w u)) * (w.completions d).card := by
  classical
  have hp : ∀ i ∈ w.cands d u, 0 ≤ FullParams.pEdge d w u i ∧ FullParams.pEdge d w u i ≤ 1 := fun i _ =>
    ⟨(logistic_pos _).le, (logistic_lt_one _).le⟩
  have hsub : ∀ S ∈ w.nbhds d u, S ⊆ w.residual.erase u := fun S hS =>
    (mem_powersetCard.1 hS).1.trans (filter_subset _ _)
  rw [sum_row d hu]
  have hN : (0 : ℝ) ≤ (w.completions d).card := by positivity
  calc ∑ S ∈ w.nbhds d u, f (rowOf (w.expose u S) u) * (((w.expose u S).completions d).card : ℝ)
      ≤ ∑ S ∈ w.nbhds d u, f (S ∪ eRow w u) * (K * ((∏ i ∈ w.cands d u,
          if i ∈ S then FullParams.pEdge d w u i else 1 - FullParams.pEdge d w u i)) * (w.completions d).card) := by
        refine sum_le_sum fun S hS => ?_
        rw [rowOf_expose hu (hsub S hS)]
        refine mul_le_mul_of_nonneg_left ?_ (hf _)
        have := hrd {S} (singleton_subset_iff.2 hS)
        simpa [FullParams.prodLaw] using this
    _ = K * (∑ S ∈ w.nbhds d u, f (S ∪ eRow w u) * ∏ i ∈ w.cands d u,
          if i ∈ S then FullParams.pEdge d w u i else 1 - FullParams.pEdge d w u i) * (w.completions d).card := by
        rw [mul_sum, sum_mul]; exact sum_congr rfl fun S _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) hN
        unfold prodE
        exact sum_le_sum_of_subset_of_nonneg (fun S hS => mem_powerset.2 (mem_powersetCard.1 hS).1)
          fun S _ _ => mul_nonneg (hf _) (weight_nonneg hp S)

/-- `nd` is even when a d-regular graph on `n` vertices exists. -/
theorem even_nd {d : ℕ} {G : Fin n → Fin n → Bool} (hG : G ∈ regAdj n d) : Even (n * d) := by
  classical
  have hG' : IsRegAdj n d G := by simpa [regAdj] using hG
  obtain ⟨hs, hdg, hdeg⟩ := hG'
  have h := even_sum_card univ G (fun i j _ _ => hs i j) (fun i _ => hdg i)
  rwa [sum_congr rfl fun i _ => hdeg i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h

/-- **Parity of the residual degree sum**: at a consistent node it has the parity of `nd`. -/
theorem even_resSum {d : ℕ} {w : RegNode n} (hw : w.Consistent d) (hnd : Even (n * d)) :
    Even (∑ i ∈ w.residual, w.resDeg d i) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hR : w.residual = univ \ w.E := rfl
  -- residual vertices: `y_i + r_i = d`
  have hres : ∑ i ∈ w.residual, w.resDeg d i + ∑ i ∈ w.residual, (w.E.filter fun e => w.A e i = true).card =
      w.residual.card * d := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    have := h4 i (by rw [hR] at hi; exact (mem_sdiff.1 hi).2)
    unfold resDeg; omega
  -- exposed vertices: `d = #(E-neighbours) + #(residual neighbours)`
  have hexp : ∑ e ∈ w.E, (w.E.filter fun j => w.A e j = true).card +
      ∑ e ∈ w.E, (w.residual.filter fun j => w.A e j = true).card = w.E.card * d := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [← h3 e he, card_row_split w.E (fun j => w.A e j = true), hR]
  have hdc : ∑ e ∈ w.E, (w.residual.filter fun j => w.A e j = true).card =
      ∑ i ∈ w.residual, (w.E.filter fun e => w.A e i = true).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e j => w.A e j = true)
  have hev := even_sum_card w.E w.A (fun i j hi _ => h1 i j (Or.inl hi)) (fun i _ => h2 i)
  have hcard : w.E.card + w.residual.card = n := by
    rw [hR, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ w.E; rw [Fintype.card_fin] at this; omega
  obtain ⟨k, hk⟩ := hev
  have hn : n * d = w.E.card * d + w.residual.card * d := by
    calc n * d = (w.E.card + w.residual.card) * d := by rw [hcard]
      _ = _ := by ring
  have key : ∑ i ∈ w.residual, w.resDeg d i + n * d = 2 * (w.residual.card * d + k) := by
    rw [hn]; omega
  have : Even (∑ i ∈ w.residual, w.resDeg d i + n * d) := ⟨w.residual.card * d + k, by omega⟩
  exact (Nat.even_add.1 this).2 hnd

/-! ### Near-regular nodes -/

theorem sum_resSeq (d : ℕ) (c : RegNode n) :
    ∑ j, FullParams.resSeq d c j = ∑ i ∈ c.residual, c.resDeg d i := by
  unfold FullParams.resSeq
  rw [← sum_coe_sort c.residual]
  exact Fintype.sum_equiv (c.residual.orderIsoOfFin rfl).toEquiv _ _ fun j => rfl

theorem hostDeg_complete {m : ℕ} (j : Fin m) : IM.hostDeg (IM.completeHost m) j = m - 1 := by
  unfold IM.hostDeg IM.completeHost
  rw [show (univ.filter fun k => decide (j ≠ k) = true) = univ.erase j by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_erase, decide_eq_true_eq, and_true]; exact ne_comm]
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

theorem tame_mono {m : ℕ} {C C' : ℝ} {y : Fin m → ℕ} (h : IM.Tame C y) (hC : C ≤ C') : IM.Tame C' y :=
  ⟨h.1, fun j k => (h.2 j k).trans hC⟩

/-- **Near-regular nodes, β\*.** If the residual degrees are within `a` of `l(m − 1)` and the MV radius `ρ` is `< 1`,
then `β*` is within `ρ` of `logit(l)/2` and the residual sequence is `2ρ`-tame. -/
theorem node_beta (d : ℕ) (c : RegNode n) (hm : 6 ≤ c.m) (l a : ℝ) (hl0 : 0 < l) (hl : l < 1)
    (hy : ∀ i ∈ c.residual, |(c.resDeg d i : ℝ) - l * ((c.m : ℝ) - 1)| ≤ a)
    (hρ : IM.nrRadius c.m l a < 1) :
    (∀ i ∈ c.residual, |FullParams.betaAt d c i - Real.log (l / (1 - l)) / 2| ≤ IM.nrRadius c.m l a) ∧
      IM.Tame (2 * IM.nrRadius c.m l a) (FullParams.resSeq d c) := by
  have hy' : ∀ j, |(FullParams.resSeq d c j : ℝ) - l * ((c.m : ℝ) - 1)| ≤ a := fun j =>
    hy _ (c.residual.orderEmbOfFin_mem rfl j)
  obtain ⟨hb, hdel⟩ := IM.nearReg_beta hm (FullParams.resSeq d c) l a hl0 hl hy' hρ
  refine ⟨fun i hi => ?_, hdel, fun j k => ?_⟩
  · unfold FullParams.betaAt; simp only [hi, ↓reduceDIte]; exact hb _
  · have h1 := hb j; have h2 := hb k
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith

/-- **Near-regular nodes, II.1.** Under `node_beta`'s hypotheses, with `a ≤ l(m − 1)/5`, `l ≤ 1/2`, `2ρ ≤ C`,
`B m^{σ−1} ≤ l/4` and an even residual degree sum, the residual sequence satisfies II.1. -/
theorem node_IIone (d : ℕ) (c : RegNode n) (hm : 6 ≤ c.m) (σ B C l a : ℝ) (hl0 : 0 < l) (hl : l ≤ 1 / 2)
    (hy : ∀ i ∈ c.residual, |(c.resDeg d i : ℝ) - l * ((c.m : ℝ) - 1)| ≤ a) (ha : a ≤ l * ((c.m : ℝ) - 1) / 5)
    (hρ : IM.nrRadius c.m l a < 1) (hC : 2 * IM.nrRadius c.m l a ≤ C)
    (hB : B * (c.m : ℝ) ^ (σ - 1) ≤ l / 4) (heven : Even (∑ i ∈ c.residual, c.resDeg d i)) :
    IM.IIone σ B C (FullParams.resSeq d c) := by
  obtain ⟨-, htame⟩ := node_beta d c hm l a hl0 (by linarith) hy hρ
  have hm6 : (6 : ℝ) ≤ c.m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (c.m : ℝ) - 1 := by linarith
  have hy' : ∀ j, |(FullParams.resSeq d c j : ℝ) - l * ((c.m : ℝ) - 1)| ≤ a := fun j =>
    hy _ (c.residual.orderEmbOfFin_mem rfl j)
  -- the density is within `l/5` of `l`
  have hden : IM.density (IM.completeHost c.m) (FullParams.resSeq d c) =
      (∑ j, (FullParams.resSeq d c j : ℝ)) / ((c.m : ℝ) * ((c.m : ℝ) - 1)) := by
    unfold IM.density
    congr 1
    rw [sum_congr rfl fun j _ => by rw [hostDeg_complete], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 1 ≤ c.m := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  have hmpos : (0 : ℝ) < c.m := by linarith
  have hsum_lo : (c.m : ℝ) * (l * ((c.m : ℝ) - 1) - a) ≤ ∑ j, (FullParams.resSeq d c j : ℝ) := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin c.m))) => (abs_le.1 (hy' j)).1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith [show ∑ j : Fin c.m, ((FullParams.resSeq d c j : ℝ) - l * ((c.m : ℝ) - 1)) =
      ∑ j, (FullParams.resSeq d c j : ℝ) - c.m * (l * ((c.m : ℝ) - 1)) by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
  have hsum_hi : ∑ j, (FullParams.resSeq d c j : ℝ) ≤ (c.m : ℝ) * (l * ((c.m : ℝ) - 1) + a) := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin c.m))) => (abs_le.1 (hy' j)).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith [show ∑ j : Fin c.m, ((FullParams.resSeq d c j : ℝ) - l * ((c.m : ℝ) - 1)) =
      ∑ j, (FullParams.resSeq d c j : ℝ) - c.m * (l * ((c.m : ℝ) - 1)) by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
  have hD : 0 < (c.m : ℝ) * ((c.m : ℝ) - 1) := mul_pos hmpos hm1
  have hlo : 4 * l / 5 ≤ IM.density (IM.completeHost c.m) (FullParams.resSeq d c) := by
    rw [hden, le_div_iff₀ hD]; nlinarith
  have hhi : IM.density (IM.completeHost c.m) (FullParams.resSeq d c) ≤ 6 * l / 5 := by
    rw [hden, div_le_iff₀ hD]; nlinarith
  refine ⟨?_, tame_mono htame hC, by linarith, ?_⟩
  · rw [show (∑ j, FullParams.resSeq d c j) = ∑ i ∈ c.residual, c.resDeg d i from sum_resSeq d c]; exact heven
  · unfold IM.bigLambda
    have h1 : 0 ≤ 1 - IM.density (IM.completeHost c.m) (FullParams.resSeq d c) - 2 / 5 := by linarith
    nlinarith

/-- **Edge probabilities at a near-regular node**: `p = l e^{±2ρ}` and `1 − p = (1 − l) e^{±2ρ}`. -/
theorem node_pEdge (d : ℕ) (c : RegNode n) (l ρ : ℝ) (hl0 : 0 < l) (hl : l < 1)
    (hβ : ∀ i ∈ c.residual, |FullParams.betaAt d c i - Real.log (l / (1 - l)) / 2| ≤ ρ)
    {u i : Fin n} (hu : u ∈ c.residual) (hi : i ∈ c.residual) :
    Real.exp (-(2 * ρ)) * l ≤ FullParams.pEdge d c u i ∧ FullParams.pEdge d c u i ≤ Real.exp (2 * ρ) * l ∧
      Real.exp (-(2 * ρ)) * (1 - l) ≤ 1 - FullParams.pEdge d c u i ∧
      1 - FullParams.pEdge d c u i ≤ Real.exp (2 * ρ) * (1 - l) := by
  set c₀ := Real.log (l / (1 - l)) / 2 with hc₀
  have hlc : IM.logistic (c₀ + c₀) = l := by
    rw [hc₀, ← two_mul, mul_div_cancel₀ _ two_ne_zero, IM.logistic_logit hl0 hl]
  have hlc' : IM.logistic (-(c₀ + c₀)) = 1 - l := by rw [← IM.one_sub_logistic, hlc]
  set t := (FullParams.betaAt d c u - c₀) + (FullParams.betaAt d c i - c₀) with ht
  have htb : |t| ≤ 2 * ρ := by
    have h1 := hβ u hu; have h2 := hβ i hi
    rw [ht]; calc |_| ≤ |FullParams.betaAt d c u - c₀| + |FullParams.betaAt d c i - c₀| := abs_add_le _ _
      _ ≤ 2 * ρ := by linarith
  have hp : FullParams.pEdge d c u i = IM.logistic ((c₀ + c₀) + t) := by
    unfold FullParams.pEdge; congr 1; rw [ht]; ring
  have hq : 1 - FullParams.pEdge d c u i = IM.logistic (-(c₀ + c₀) + -t) := by
    rw [hp, IM.one_sub_logistic]; congr 1; ring
  have e1 : Real.exp |t| ≤ Real.exp (2 * ρ) := Real.exp_le_exp.2 htb
  have e2 : Real.exp (-(2 * ρ)) ≤ Real.exp (-|t|) := Real.exp_le_exp.2 (by linarith)
  have a1 := IM.logistic_add_le (c₀ + c₀) t
  have a2 := IM.le_logistic_add (c₀ + c₀) t
  have b1 := IM.logistic_add_le (-(c₀ + c₀)) (-t)
  have b2 := IM.le_logistic_add (-(c₀ + c₀)) (-t)
  rw [abs_neg] at b1 b2
  rw [hlc] at a1 a2; rw [hlc'] at b1 b2
  have hl' : 0 < 1 - l := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp]; exact le_trans (mul_le_mul_of_nonneg_right e2 hl0.le) a2
  · rw [hp]; exact a1.trans (mul_le_mul_of_nonneg_right e1 hl0.le)
  · rw [hq]; exact le_trans (mul_le_mul_of_nonneg_right e2 hl'.le) b2
  · rw [hq]; exact b1.trans (mul_le_mul_of_nonneg_right e1 hl'.le)

/-! ### Chernoff bounds under the product law -/

theorem sum_ite_card (S T : Finset (Fin n)) (c : ℝ) :
    ∑ i ∈ S, (if i ∈ T then c else 0) = c * (S ∩ T).card := by
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]

theorem prodE_exp_card_le {C T : Finset (Fin n)} (hT : T ⊆ C) {p : Fin n → ℝ}
    (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1) (c : ℝ) :
    prodE C p (fun S => Real.exp (c * (S ∩ T).card)) ≤ Real.exp (∑ i ∈ T, p i * (Real.exp c - 1)) := by
  have h := prodE_exp_le hp (fun i => if i ∈ T then c else 0)
  have e1 : (fun S : Finset (Fin n) => Real.exp (∑ i ∈ S, if i ∈ T then c else 0)) =
      fun S => Real.exp (c * (S ∩ T).card) := by
    funext S; rw [sum_ite_card]
  have e2 : ∑ i ∈ C, p i * (Real.exp (if i ∈ T then c else 0) - 1) = ∑ i ∈ T, p i * (Real.exp c - 1) := by
    rw [← sum_subset hT (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]
  rw [e1, e2] at h; exact h

/-- **Lower tail** under the product law: `P(|S ∩ T| ≤ a) ≤ exp(φa + p₋|T|(e^{−φ} − 1))`. -/
theorem prodE_lower {C T : Finset (Fin n)} (hT : T ⊆ C) {p : Fin n → ℝ} (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    {plo : ℝ} (hplo : ∀ i ∈ T, plo ≤ p i) (φ a : ℝ) (hφ : 0 ≤ φ) :
    prodE C p (fun S => if ((S ∩ T).card : ℝ) ≤ a then 1 else 0) ≤
      Real.exp (φ * a + plo * T.card * (Real.exp (-φ) - 1)) := by
  have hle : ∀ S ⊆ C, (if ((S ∩ T).card : ℝ) ≤ a then (1 : ℝ) else 0) ≤
      Real.exp (φ * a) * Real.exp (-φ * (S ∩ T).card) := by
    intro S _
    split_ifs with h
    · rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    · positivity
  refine (prodE_mono hp hle).trans ?_
  rw [prodE_smul, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((prodE_exp_card_le hT hp (-φ)).trans (Real.exp_le_exp.2 ?_))
    (Real.exp_pos _).le
  have hneg : Real.exp (-φ) - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hφ)]
  calc ∑ i ∈ T, p i * (Real.exp (-φ) - 1) ≤ ∑ i ∈ T, plo * (Real.exp (-φ) - 1) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonpos_right (hplo i hi) hneg
    _ = plo * T.card * (Real.exp (-φ) - 1) := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Upper tail** under the product law: `P(|S ∩ T| ≥ a) ≤ exp(−φa + p₊|T|(e^φ − 1))`. -/
theorem prodE_upper {C T : Finset (Fin n)} (hT : T ⊆ C) {p : Fin n → ℝ} (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    {phi : ℝ} (hphi : ∀ i ∈ T, p i ≤ phi) (φ a : ℝ) (hφ : 0 ≤ φ) :
    prodE C p (fun S => if a ≤ ((S ∩ T).card : ℝ) then 1 else 0) ≤
      Real.exp (-(φ * a) + phi * T.card * (Real.exp φ - 1)) := by
  have hle : ∀ S ⊆ C, (if a ≤ ((S ∩ T).card : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (-(φ * a)) * Real.exp (φ * (S ∩ T).card) := by
    intro S _
    split_ifs with h
    · rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    · positivity
  refine (prodE_mono hp hle).trans ?_
  rw [prodE_smul, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((prodE_exp_card_le hT hp φ).trans (Real.exp_le_exp.2 ?_))
    (Real.exp_pos _).le
  have hpos : 0 ≤ Real.exp φ - 1 := by linarith [Real.one_le_exp hφ]
  calc ∑ i ∈ T, p i * (Real.exp φ - 1) ≤ ∑ i ∈ T, phi * (Real.exp φ - 1) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hphi i hi) hpos
    _ = phi * T.card * (Real.exp φ - 1) := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Lower tail of the complement** under the product law:
`P(|T| − |S ∩ T| ≤ a) ≤ exp(φa − q₋|T|(1 − e^{−φ}))` when `1 − p_i ≥ q₋` on `T`. -/
theorem prodE_compl {C T : Finset (Fin n)} (hT : T ⊆ C) {p : Fin n → ℝ} (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    {qlo : ℝ} (hqlo : ∀ i ∈ T, qlo ≤ 1 - p i) (φ a : ℝ) (hφ : 0 ≤ φ) :
    prodE C p (fun S => if (T.card : ℝ) - (S ∩ T).card ≤ a then 1 else 0) ≤
      Real.exp (φ * a - qlo * T.card * (1 - Real.exp (-φ))) := by
  have hle : ∀ S ⊆ C, (if (T.card : ℝ) - (S ∩ T).card ≤ a then (1 : ℝ) else 0) ≤
      Real.exp (φ * a - φ * T.card) * Real.exp (φ * (S ∩ T).card) := by
    intro S _
    split_ifs with h
    · rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    · positivity
  refine (prodE_mono hp hle).trans ?_
  rw [prodE_smul]
  -- exact MGF on `T`
  have hex := prodE_exp C p (fun i => if i ∈ T then φ else 0)
  have e1 : (fun S : Finset (Fin n) => Real.exp (∑ i ∈ S, if i ∈ T then φ else 0)) =
      fun S => Real.exp (φ * (S ∩ T).card) := by
    funext S; rw [sum_ite_card]
  rw [e1] at hex
  rw [hex]
  have e2 : ∏ i ∈ C, (1 - p i + p i * Real.exp (if i ∈ T then φ else 0)) =
      ∏ i ∈ T, (1 - p i + p i * Real.exp φ) := by
    rw [← prod_subset hT (fun i _ hi => by simp [hi])]
    exact prod_congr rfl fun i hi => by simp [hi]
  rw [e2]
  have hfac : ∀ i ∈ T, Real.exp (-φ) * (1 - p i + p i * Real.exp φ) ≤
      Real.exp (-(qlo * (1 - Real.exp (-φ)))) := by
    intro i hi
    have hφ' : Real.exp (-φ) * Real.exp φ = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp (-φ) * (1 - p i + p i * Real.exp φ) = 1 - (1 - p i) * (1 - Real.exp (-φ)) := by
      linear_combination (p i) * hφ'
    rw [h1]
    have hq := hqlo i hi
    have hneg : 0 ≤ 1 - Real.exp (-φ) := by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hφ)]
    calc 1 - (1 - p i) * (1 - Real.exp (-φ)) ≤ 1 + -(qlo * (1 - Real.exp (-φ))) := by nlinarith
      _ ≤ Real.exp (-(qlo * (1 - Real.exp (-φ)))) := by
          have := Real.add_one_le_exp (-(qlo * (1 - Real.exp (-φ)))); linarith
  have hprod : Real.exp (-(φ * T.card)) * ∏ i ∈ T, (1 - p i + p i * Real.exp φ) ≤
      Real.exp (-(qlo * T.card * (1 - Real.exp (-φ)))) := by
    have e3 : Real.exp (-(φ * T.card)) = ∏ i ∈ T, Real.exp (-φ) := by
      rw [prod_const, ← Real.exp_natCast_mul]; congr 1; ring
    have e4 : Real.exp (-(qlo * T.card * (1 - Real.exp (-φ)))) =
        ∏ i ∈ T, Real.exp (-(qlo * (1 - Real.exp (-φ)))) := by
      rw [prod_const, ← Real.exp_natCast_mul]; congr 1; ring
    rw [e3, e4, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => ?_) hfac
    have := hp i (hT hi)
    have : 0 ≤ 1 - p i + p i * Real.exp φ := by nlinarith [Real.exp_pos φ]
    positivity
  calc Real.exp (φ * a - φ * T.card) * ∏ i ∈ T, (1 - p i + p i * Real.exp φ)
      = Real.exp (φ * a) * (Real.exp (-(φ * T.card)) * ∏ i ∈ T, (1 - p i + p i * Real.exp φ)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (φ * a) * Real.exp (-(qlo * T.card * (1 - Real.exp (-φ)))) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- MGF of a two-weight count under the product law, for disjoint `T₁, T₂ ⊆ C`. -/
theorem prodE_two {C T₁ T₂ : Finset (Fin n)} (h₁ : T₁ ⊆ C) (h₂ : T₂ ⊆ C) (hd : Disjoint T₁ T₂) {p : Fin n → ℝ}
    (hp : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1) (a₁ a₂ : ℝ) :
    prodE C p (fun S => Real.exp (a₁ * (S ∩ T₁).card + a₂ * (S ∩ T₂).card)) ≤
      Real.exp (∑ i ∈ T₁, p i * (Real.exp a₁ - 1) + ∑ i ∈ T₂, p i * (Real.exp a₂ - 1)) := by
  classical
  set c : Fin n → ℝ := fun i => (if i ∈ T₁ then a₁ else 0) + (if i ∈ T₂ then a₂ else 0) with hc
  have h := prodE_exp_le hp c
  have e1 : (fun S : Finset (Fin n) => Real.exp (∑ i ∈ S, c i)) =
      fun S => Real.exp (a₁ * (S ∩ T₁).card + a₂ * (S ∩ T₂).card) := by
    funext S; rw [hc]; simp only; rw [sum_add_distrib, sum_ite_card, sum_ite_card]
  have e2 : ∑ i ∈ C, p i * (Real.exp (c i) - 1) =
      ∑ i ∈ T₁, p i * (Real.exp a₁ - 1) + ∑ i ∈ T₂, p i * (Real.exp a₂ - 1) := by
    have hterm : ∀ i ∈ C, p i * (Real.exp (c i) - 1) =
        (if i ∈ T₁ then p i * (Real.exp a₁ - 1) else 0) + (if i ∈ T₂ then p i * (Real.exp a₂ - 1) else 0) := by
      intro i _
      rw [hc]
      by_cases i1 : i ∈ T₁
      · have i2 : i ∉ T₂ := disjoint_left.1 hd i1
        simp [i1, i2]
      · by_cases i2 : i ∈ T₂ <;> simp [i1, i2]
    rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2 h₁,
      inter_eq_right.2 h₂]
  rw [e1, e2] at h; exact h

/-- `Σ_{i ∈ T} p_i (e^a − 1) ≤ p₊ |T| (e^a − 1)` for `a ≥ 0`, `p ≤ p₊` on `T`. -/
theorem sum_exp_upper {T : Finset (Fin n)} {p : Fin n → ℝ} {phi a : ℝ} (hphi : ∀ i ∈ T, p i ≤ phi) (ha : 0 ≤ a) :
    ∑ i ∈ T, p i * (Real.exp a - 1) ≤ phi * T.card * (Real.exp a - 1) := by
  have h : 0 ≤ Real.exp a - 1 := by linarith [Real.one_le_exp ha]
  calc ∑ i ∈ T, p i * (Real.exp a - 1) ≤ ∑ i ∈ T, phi * (Real.exp a - 1) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hphi i hi) h
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- `Σ_{i ∈ T} p_i (e^a − 1) ≤ p₋ |T| (e^a − 1)` for `a ≤ 0`, `p ≥ p₋` on `T`. -/
theorem sum_exp_lower {T : Finset (Fin n)} {p : Fin n → ℝ} {plo a : ℝ} (hplo : ∀ i ∈ T, plo ≤ p i) (ha : a ≤ 0) :
    ∑ i ∈ T, p i * (Real.exp a - 1) ≤ plo * T.card * (Real.exp a - 1) := by
  have h : Real.exp a - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.2 ha]
  calc ∑ i ∈ T, p i * (Real.exp a - 1) ≤ ∑ i ∈ T, plo * (Real.exp a - 1) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonpos_right (hplo i hi) h
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end RowDom

end RegularSampling
