/-
  [IM] Lemma `Deltabound` (Isaev–McKay–Zhang, JCTB 172 (2025)), proved. For `g = f ∘ T` on a box with sides `≤ z`:
  * `altSum_le_of_deriv`: peeling one coordinate at a time (`altSum_insert`, the mean value theorem on
    `s ↦ Δ_{V'}(g)(x[w := s])`, whose derivative is `Δ_{V'}(∂_w g)`) gives `|Δ_V(g)| ≤ z^{|V|} sup |∂_{v_1} ⋯ ∂_{v_t} g|`
    for every ordering `v` of `V`;
  * the chain rule `∂_v (f ∘ T) = Σ_u Π_i T_{u_i v_i} ∂_u f ∘ T` (`iteratedFDeriv_comp_mulVec_apply`);
  * `D_V` is `z^t/t!` times the sum over all `t!` orderings of `V` of `Σ_u Π_i |T_{u_i v_i}| dB(u)`, and summing over
    `V ∋ j` uses the symmetry of `dB` and the row/column sums of `|T|`.
-/
import RegularSampling.Analysis.IMProof.Daughter

namespace RegularSampling.IM

namespace DaughterAux

open Finset MeasureTheory

variable {n : ℕ}

theorem altSum_empty (g : (Fin n → ℝ) → ℂ) (x y : Fin n → ℝ) : altSum g x y ∅ = g x := by
  simp [altSum]

theorem piecewise_update_notMem {W : Finset (Fin n)} {w : Fin n} (hw : w ∉ W) (x y : Fin n → ℝ) (s : ℝ) :
    W.piecewise y (Function.update x w s) = Function.update (W.piecewise y x) w s := by
  funext i
  by_cases hi : i ∈ W
  · have : i ≠ w := fun h => hw (h ▸ hi)
    simp [Finset.piecewise_eq_of_mem _ _ _ hi, Function.update_of_ne this]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    by_cases hiw : i = w
    · subst hiw; simp
    · simp [Function.update_of_ne hiw, Finset.piecewise_eq_of_notMem _ _ _ hi]

theorem altSum_insert (g : (Fin n → ℝ) → ℂ) (x y : Fin n → ℝ) {V : Finset (Fin n)} {w : Fin n} (hw : w ∉ V) :
    altSum g x y (insert w V) = altSum g x y V - altSum g (Function.update x w (y w)) y V := by
  unfold altSum
  rw [Finset.sum_powerset_insert hw, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun W hW => ?_
  have hwW : w ∉ W := fun h => hw (Finset.mem_powerset.mp hW h)
  rw [Finset.card_insert_of_notMem hwW, Finset.piecewise_insert, piecewise_update_notMem hwW, pow_succ]
  ring

theorem hasDerivAt_altSum_update {g : (Fin n → ℝ) → ℂ} (x y : Fin n → ℝ) {V : Finset (Fin n)} {w : Fin n}
    (hw : w ∉ V) (s : ℝ) (hg : ∀ W ∈ V.powerset, DifferentiableAt ℝ g (Function.update (W.piecewise y x) w s)) :
    HasDerivAt (fun s => altSum g (Function.update x w s) y V)
      (altSum (fun φ => fderiv ℝ g φ (Pi.single w 1)) (Function.update x w s) y V) s := by
  unfold altSum
  refine HasDerivAt.fun_sum fun W hW => ?_
  have hwW : w ∉ W := fun h => hw (Finset.mem_powerset.mp hW h)
  simp only [piecewise_update_notMem hwW]
  exact ((hg W hW).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update _ w s)).const_mul _

theorem iteratedFDeriv_snoc {g : (Fin n → ℝ) → ℂ} {ξ : Fin n → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g ξ) (k : ℕ)
    (m : Fin k → (Fin n → ℝ)) (w' : Fin n → ℝ) :
    iteratedFDeriv ℝ (k + 1) g ξ (Fin.snoc m w') = iteratedFDeriv ℝ k (fun φ => fderiv ℝ g φ w') ξ m := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have hd : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ g) ξ :=
    hg.fderiv_right (by exact_mod_cast (le_top : ((k : ℕ∞) + 1) ≤ ⊤))
  have h := (ContinuousLinearMap.apply ℝ ℂ w').iteratedFDeriv_comp_left hd (i := k) le_rfl
  have : (fun φ => fderiv ℝ g φ w') = (ContinuousLinearMap.apply ℝ ℂ w') ∘ (fderiv ℝ g) := rfl
  rw [this, h]
  rfl

theorem update_mem_box {lo hi x : Fin n → ℝ} (hx : x ∈ box lo hi) {w : Fin n} {s : ℝ}
    (hs : s ∈ Set.Icc (lo w) (hi w)) : Function.update x w s ∈ box lo hi := by
  unfold box at hx ⊢
  rw [Set.mem_univ_pi] at hx ⊢
  intro j
  by_cases hj : j = w
  · subst hj; simpa using hs
  · rw [Function.update_of_ne hj]; exact hx j

/-- **The alternating sum is bounded by mixed partial derivatives**: `|Δ_V(g)(x, y)| ≤ z^k K` if `V` is the image of
an injective `v : Fin k → Fin n` and `|∂_{v_1} ⋯ ∂_{v_k} g| ≤ K` on the box. -/
theorem altSum_le_of_deriv {lo hi : Fin n → ℝ} {z : ℝ} (hz : ∀ j, hi j - lo j ≤ z)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hBU : box lo hi ⊆ U) :
    ∀ (k : ℕ) (v : Fin k → Fin n), Function.Injective v → ∀ (g : (Fin n → ℝ) → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) g U → ∀ K : ℝ,
      (∀ ξ ∈ box lo hi, ‖iteratedFDeriv ℝ k g ξ (fun i => Pi.single (v i) 1)‖ ≤ K) →
        ∀ x ∈ box lo hi, ∀ y ∈ box lo hi, ‖altSum g x y (univ.image v)‖ ≤ z ^ k * K := by
  intro k
  induction k with
  | zero =>
    intro v _ g _ K hK x hx y _
    have : (univ : Finset (Fin 0)).image v = ∅ := by simp
    rw [this, altSum_empty, pow_zero, one_mul]
    simpa using hK x hx
  | succ k ih =>
    intro v hv g hg K hK x hx y hy
    set v' : Fin k → Fin n := Fin.init v with hv'def
    set w := v (Fin.last k) with hwdef
    have hv' : Function.Injective v' := hv.comp (Fin.castSucc_injective k)
    have hwV : w ∉ univ.image v' := by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro i hi
      exact (Fin.castSucc_lt_last i).ne (hv hi)
    have himg : univ.image v = insert w (univ.image v') := by
      ext a
      simp only [mem_image, mem_univ, true_and, mem_insert]
      rw [Fin.exists_fin_succ']
      constructor
      · rintro (⟨i, hi⟩ | h)
        · exact Or.inr ⟨i, hi⟩
        · exact Or.inl h.symm
      · rintro (h | ⟨i, hi⟩)
        · exact Or.inr h.symm
        · exact Or.inl ⟨i, hi⟩
    rw [himg, altSum_insert g x y hwV]
    set V' := univ.image v' with hV'
    set gw : (Fin n → ℝ) → ℂ := fun φ => fderiv ℝ g φ (Pi.single w 1) with hgw
    have hgwc : ContDiffOn ℝ (⊤ : ℕ∞) gw U :=
      (hg.fderiv_of_isOpen hU (by exact_mod_cast (le_top : ((⊤ : ℕ∞) + 1) ≤ ⊤))).clm_apply contDiffOn_const
    have hKw : ∀ ξ ∈ box lo hi, ‖iteratedFDeriv ℝ k gw ξ (fun i => Pi.single (v' i) 1)‖ ≤ K := fun ξ hξ => by
      have h := hK ξ hξ
      have hsn : (fun i => Pi.single (v i) (1 : ℝ)) =
          Fin.snoc (α := fun _ => Fin n → ℝ) (fun i => Pi.single (v' i) 1) (Pi.single w 1) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hwdef]
        · simp [hv'def, Fin.init]
      rw [hsn, iteratedFDeriv_snoc ((hg ξ (hBU hξ)).contDiffAt (hU.mem_nhds (hBU hξ)))] at h
      exact h
    have hupd : ∀ s ∈ Set.Icc (lo w) (hi w), ∀ W ∈ V'.powerset,
        Function.update (W.piecewise y x) w s ∈ box lo hi := fun s hs W _ =>
      update_mem_box (Finset.piecewise_mem_set_pi W hy hx) hs
    have hderiv : ∀ s ∈ Set.Icc (lo w) (hi w),
        HasDerivWithinAt (fun s => altSum g (Function.update x w s) y V')
          (altSum gw (Function.update x w s) y V') (Set.Icc (lo w) (hi w)) s := fun s hs =>
      (hasDerivAt_altSum_update x y hwV s fun W hW =>
        ((hg _ (hBU (hupd s hs W hW))).contDiffAt (hU.mem_nhds (hBU (hupd s hs W hW)))).differentiableAt
          (by simp)).hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Icc (lo w) (hi w), ‖altSum gw (Function.update x w s) y V'‖ ≤ z ^ k * K :=
      fun s hs => ih v' hv' gw hgwc K hKw _ (update_mem_box hx hs) y hy
    have hxw : x w ∈ Set.Icc (lo w) (hi w) := by unfold box at hx; exact (Set.mem_univ_pi.mp hx) w
    have hyw : y w ∈ Set.Icc (lo w) (hi w) := by unfold box at hy; exact (Set.mem_univ_pi.mp hy) w
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _) hyw hxw
    simp only [Function.update_eq_self] at hmvt
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
    have hz0 : 0 ≤ z := le_trans (by linarith [hxw.1, hxw.2]) (hz w)
    have hdist : ‖x w - y w‖ ≤ z := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hxw.1, hxw.2, hyw.1, hyw.2, hz w]
    calc ‖altSum g x y V' - altSum g (Function.update x w (y w)) y V'‖ ≤ z ^ k * K * ‖x w - y w‖ := hmvt
      _ ≤ z ^ k * K * z := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = z ^ (k + 1) * K := by ring

/-- **Chain rule** for `f ∘ T`: `∂_v (f ∘ T)(ξ) = Σ_u Π_i T_{u_i v_i} ∂_u f(Tξ)`. -/
theorem iteratedFDeriv_comp_mulVec_apply {f : (Fin n → ℝ) → ℂ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (T : Matrix (Fin n) (Fin n) ℝ) {ξ : Fin n → ℝ} (hξ : T.mulVec ξ ∈ U) (k : ℕ)
    (v : Fin k → Fin n) :
    iteratedFDeriv ℝ k (fun φ => f (T.mulVec φ)) ξ (fun i => Pi.single (v i) 1) =
      ∑ u : Fin k → Fin n, (∏ i, T (u i) (v i)) • iteratedFDeriv ℝ k f (T.mulVec ξ) (fun i => Pi.single (u i) 1) := by
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' T) with hLdef
  have hL : ∀ φ, L φ = T.mulVec φ := fun φ => by simp [hLdef]
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hξ' : L ξ ∈ U := by rw [hL]; exact hξ
  have h1 := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hU'.uniqueDiffOn hξ' (i := k)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hU' (show ξ ∈ L ⁻¹' U from hξ'),
    iteratedFDerivWithin_of_isOpen k hU hξ'] at h1
  have hfun : (fun φ => f (T.mulVec φ)) = f ∘ L := by funext φ; simp [hL]
  rw [hfun, h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hcol : ∀ i, L (Pi.single (v i) 1) = ∑ u, T u (v i) • (Pi.single u 1 : Fin n → ℝ) := fun i => by
    funext r
    simp [hL, Pi.single_apply, Finset.sum_apply]
  simp only [hcol]
  rw [ContinuousMultilinearMap.map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, ← hL ξ]

/-- `Σ_{u : u_p = u₁} dB(u) = Σ_{u : u_0 = u₁} dB(u)` for symmetric `dB`. -/
theorem sum_filter_pos_eq {t : ℕ} (dB : (Fin (t + 1) → Fin n) → ℝ)
    (hsym : ∀ u (π : Equiv.Perm (Fin (t + 1))), dB (u ∘ π) = dB u) (p : Fin (t + 1)) (u₁ : Fin n) :
    ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin n => u p = u₁), dB u =
      ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin n => u 0 = u₁), dB u := by
  refine Finset.sum_nbij' (fun u => u ∘ Equiv.swap 0 p) (fun u => u ∘ Equiv.swap 0 p) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    simpa using hu
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    simpa using hu
  · intro u _; funext i; simp
  · intro u _; funext i; simp
  · intro u _; exact (hsym u _).symm

/-- **[IM] Lemma `Deltabound`** (Isaev–McKay–Zhang, JCTB 172 (2025)). For `g = f ∘ T` on a box with sides `≤ z`,
`f` smooth on an open set containing `T(box)`, and symmetric derivative bounds `dB` with
`max_{u₁} Σ_{u₂,…,u_t} dB(u) ≤ M_t`: `Δ̂_t(g) ≤ ‖T‖_∞^{t−1} ‖T‖₁ z^t/(t−1)! · M_t` (row sums `≤ b_∞`, column sums
`≤ b₁`). -/
theorem deltabound (lo hi : Fin n → ℝ) (z : ℝ) (hlh : ∀ j, lo j ≤ hi j) (hz : ∀ j, hi j - lo j ≤ z)
    (T : Matrix (Fin n) (Fin n) ℝ) (bInf b1 : ℝ) (hrow : ∀ j, ∑ k, |T j k| ≤ bInf) (hcol : ∀ k, ∑ j, |T j k| ≤ b1)
    (f : (Fin n → ℝ) → ℂ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hTU : ∀ φ ∈ box lo hi, T.mulVec φ ∈ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (Mt : ℕ → ℝ)
    (hM : ∀ t : ℕ, ∃ dB : (Fin (t + 1) → Fin n) → ℝ,
      (∀ u, ∀ φ ∈ box lo hi, ‖pderiv f (T.mulVec φ) u‖ ≤ dB u) ∧
        (∀ u (π : Equiv.Perm (Fin (t + 1))), dB (u ∘ π) = dB u) ∧
        ∀ u₁ : Fin n, ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin n => u 0 = u₁), dB u ≤ Mt (t + 1)) :
    ∃ D, DeltaBounds (fun φ => f (T.mulVec φ)) (box lo hi) D ∧
      DhatBounds D fun t => bInf ^ (t - 1) * b1 * z ^ t / (t - 1).factorial * Mt t := by
  classical
  choose dB hdB hsym hsum using hM
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' T) with hLdef
  have hL : ∀ φ, L φ = T.mulVec φ := fun φ => by simp [hLdef]
  set g : (Fin n → ℝ) → ℂ := fun φ => f (T.mulVec φ) with hgdef
  set U' : Set (Fin n → ℝ) := L ⁻¹' U with hU'def
  have hU'o : IsOpen U' := hU.preimage L.continuous
  have hBU' : box lo hi ⊆ U' := fun φ hφ => by
    show L φ ∈ U
    rw [hL]; exact hTU φ hφ
  have hgc : ContDiffOn ℝ (⊤ : ℕ∞) g U' := by
    have h := hf.comp (s := U') L.contDiff.contDiffOn (fun φ hφ => hφ)
    refine h.congr fun φ _ => ?_
    simp [hgdef, hL]
  have hboxc : IsCompact (box lo hi) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨D0, hD0⟩ := hboxc.exists_bound_of_continuousOn (hgc.continuousOn.mono hBU')
  have hlo : lo ∈ box lo hi := Set.mem_univ_pi.mpr fun j => ⟨le_rfl, hlh j⟩
  have hdB0 : ∀ t u, 0 ≤ dB t u := fun t u => (norm_nonneg _).trans (hdB t u lo hlo)
  set S : ∀ t : ℕ, (Fin (t + 1) → Fin n) → ℝ :=
    fun t v => ∑ u : Fin (t + 1) → Fin n, (∏ i, |T (u i) (v i)|) * dB t u with hS
  have hS0 : ∀ t v, 0 ≤ S t v := fun t v =>
    sum_nonneg fun u _ => mul_nonneg (prod_nonneg fun i _ => abs_nonneg _) (hdB0 t u)
  set fib : ∀ t : ℕ, Finset (Fin n) → Finset (Fin (t + 1) → Fin n) :=
    fun t V => univ.filter fun v => Function.Injective v ∧ univ.image v = V with hfib
  -- the bound for one ordering
  have hkey : ∀ t (v : Fin (t + 1) → Fin n), Function.Injective v → ∀ x ∈ box lo hi, ∀ y ∈ box lo hi,
      ‖altSum g x y (univ.image v)‖ ≤ z ^ (t + 1) * S t v := fun t v hv x hx y hy => by
    refine altSum_le_of_deriv hz hU'o hBU' (t + 1) v hv g hgc (S t v) (fun ξ hξ => ?_) x hx y hy
    rw [iteratedFDeriv_comp_mulVec_apply hU hf T (hTU ξ hξ) (t + 1) v]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    have h := hdB t u ξ hξ
    unfold pderiv at h
    exact mul_le_mul_of_nonneg_left h (prod_nonneg fun i _ => abs_nonneg _)
  -- each `V` of size `t + 1` has at least `(t + 1)!` orderings
  have hfibcard : ∀ t (V : Finset (Fin n)), V.card = t + 1 → ((t + 1).factorial : ℝ) ≤ (fib t V).card :=
    fun t V hV => by
      have hevinj : Function.Injective (V.orderEmbOfFin hV) := (V.orderEmbOfFin hV).injective
      have hevim : univ.image (V.orderEmbOfFin hV) = V := V.image_orderEmbOfFin_univ hV
      have h := card_le_card_of_injOn (s := (univ : Finset (Equiv.Perm (Fin (t + 1))))) (t := fib t V)
        (fun π => (V.orderEmbOfFin hV) ∘ π) (fun π _ => by
          simp only [hfib, coe_filter, Set.mem_setOf_eq, mem_univ, true_and]
          refine ⟨hevinj.comp π.injective, ?_⟩
          rw [← Finset.image_image, Finset.image_univ_equiv, hevim])
        (fun π _ π' _ h => Equiv.ext fun i => hevinj (congrFun h i))
      rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
      exact_mod_cast h
  refine ⟨fun V => if V.card = 0 then D0 else
    z ^ V.card * (∑ v ∈ fib (V.card - 1) V, S (V.card - 1) v) / (V.card).factorial, ?_, ?_⟩
  · intro V x y hx hy
    by_cases hV0 : V.card = 0
    · simp only [hV0, ↓reduceIte]
      rw [Finset.card_eq_zero.mp hV0, altSum_empty]
      exact hD0 x hx
    · simp only [hV0, ↓reduceIte]
      obtain ⟨t, ht⟩ : ∃ t, V.card = t + 1 := ⟨V.card - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel]
      have hall : ∀ v ∈ fib t V, ‖altSum g x y V‖ ≤ z ^ (t + 1) * S t v := fun v hv => by
        simp only [hfib, mem_filter, mem_univ, true_and] at hv
        rw [← hv.2]; exact hkey t v hv.1 x hx y hy
      have hsumle : ((fib t V).card : ℝ) * ‖altSum g x y V‖ ≤ ∑ v ∈ fib t V, z ^ (t + 1) * S t v := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hall
      have hfc := hfibcard t V ht
      rw [le_div_iff₀ (by positivity), ← mul_sum] at *
      calc ‖altSum g x y V‖ * ((t + 1).factorial : ℝ) ≤ ‖altSum g x y V‖ * (fib t V).card :=
            mul_le_mul_of_nonneg_left hfc (norm_nonneg _)
        _ = ((fib t V).card : ℝ) * ‖altSum g x y V‖ := mul_comm _ _
        _ ≤ z ^ (t + 1) * ∑ v ∈ fib t V, S t v := hsumle
  · intro t ht j
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    beta_reduce
    rw [Nat.add_sub_cancel]
    set A := (univ.powersetCard (s + 1)).filter (fun V : Finset (Fin n) => j ∈ V) with hA
    have hDV : ∀ V ∈ A, (if V.card = 0 then D0 else
        z ^ V.card * (∑ v ∈ fib (V.card - 1) V, S (V.card - 1) v) / (V.card).factorial) =
          z ^ (s + 1) / ((s + 1).factorial : ℝ) * ∑ v ∈ fib s V, S s v := fun V hV => by
      have hc : V.card = s + 1 := (mem_powersetCard.mp (mem_filter.mp hV).1).2
      have e : V.card - 1 = s := by omega
      have hne : V.card ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [e, hc]
      ring
    rw [sum_congr rfl hDV, ← mul_sum]
    have hb0 : 0 ≤ bInf := (sum_nonneg fun k _ => abs_nonneg (T j k)).trans (hrow j)
    have hb10 : 0 ≤ b1 := (sum_nonneg fun k _ => abs_nonneg (T k j)).trans (hcol j)
    have hz0 : 0 ≤ z := (by linarith [hlh j] : (0 : ℝ) ≤ hi j - lo j).trans (hz j)
    have hMt0 : 0 ≤ Mt (s + 1) := (sum_nonneg fun u _ => hdB0 s u).trans (hsum s j)
    -- regroup by the ordering
    have hstepA : ∑ V ∈ A, ∑ v ∈ fib s V, S s v ≤
        ∑ v : Fin (s + 1) → Fin n, if j ∈ univ.image v then S s v else 0 := by
      simp only [hfib, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      by_cases hj : j ∈ univ.image v
      · rw [if_pos hj]
        calc ∑ V ∈ A, (if Function.Injective v ∧ univ.image v = V then S s v else 0)
            ≤ ∑ V ∈ A, (if univ.image v = V then S s v else 0) :=
              sum_le_sum fun V _ => by
                by_cases h1 : Function.Injective v ∧ univ.image v = V
                · rw [if_pos h1, if_pos h1.2]
                · rw [if_neg h1]; split_ifs <;> simp [hS0]
          _ ≤ S s v := by rw [sum_ite_eq]; split_ifs <;> simp [hS0]
      · rw [if_neg hj]
        refine (sum_eq_zero fun V hV => ?_).le
        have hjV : j ∈ V := (mem_filter.mp hV).2
        rw [if_neg]
        rintro ⟨_, h⟩
        exact hj (h ▸ hjV)
    have hstepB : ∀ v : Fin (s + 1) → Fin n, (if j ∈ univ.image v then S s v else 0) ≤
        ∑ p : Fin (s + 1), if v p = j then S s v else 0 := fun v => by
      split_ifs with hj
      · obtain ⟨p, -, hp⟩ := mem_image.mp hj
        have := single_le_sum (f := fun p => if v p = j then S s v else 0)
          (fun p _ => by split_ifs <;> simp [hS0]) (mem_univ p)
        simpa [hp] using this
      · exact sum_nonneg fun p _ => by split_ifs <;> simp [hS0]
    have hstepC : ∀ p : Fin (s + 1), ∑ v : Fin (s + 1) → Fin n, (if v p = j then S s v else 0) ≤
        bInf ^ s * b1 * Mt (s + 1) := fun p => by
      have hpi : univ.filter (fun v : Fin (s + 1) → Fin n => v p = j) =
          Fintype.piFinset (fun i => if i = p then ({j} : Finset (Fin n)) else univ) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro h i
          split_ifs with hi
          · subst hi; simp [h]
          · exact mem_univ _
        · intro h
          have := h p
          simpa using this
      rw [← sum_filter, hpi]
      simp only [hS]
      rw [sum_comm]
      have hinner : ∀ u : Fin (s + 1) → Fin n,
          ∑ v ∈ Fintype.piFinset (fun i => if i = p then ({j} : Finset (Fin n)) else univ),
            (∏ i, |T (u i) (v i)|) * dB s u ≤ |T (u p) j| * bInf ^ s * dB s u := fun u => by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hdB0 s u)
        rw [← Finset.prod_univ_sum (fun i => if i = p then ({j} : Finset (Fin n)) else univ)
          (fun i w => |T (u i) w|), ← Finset.mul_prod_erase univ _ (mem_univ p)]
        simp only [↓reduceIte, sum_singleton]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ∏ i ∈ univ.erase p, (∑ w ∈ (if i = p then ({j} : Finset (Fin n)) else univ), |T (u i) w|)
            ≤ ∏ _i ∈ univ.erase p, bInf := by
              refine Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun w _ => abs_nonneg _) fun i hi => ?_
              rw [if_neg (ne_of_mem_erase hi)]
              exact hrow (u i)
          _ = bInf ^ s := by
              rw [prod_const, card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      refine (sum_le_sum fun u _ => hinner u).trans ?_
      have hfw := Finset.sum_fiberwise (univ : Finset (Fin (s + 1) → Fin n)) (fun u => u p)
        (fun u => |T (u p) j| * bInf ^ s * dB s u)
      rw [← hfw]
      have hfib2 : ∀ u₁ : Fin n, ∑ u ∈ univ.filter (fun u : Fin (s + 1) → Fin n => u p = u₁),
          |T (u p) j| * bInf ^ s * dB s u = |T u₁ j| * bInf ^ s *
            ∑ u ∈ univ.filter (fun u : Fin (s + 1) → Fin n => u p = u₁), dB s u := fun u₁ => by
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        rw [(mem_filter.mp hu).2]
      simp only [hfib2, sum_filter_pos_eq (dB s) (hsym s) p]
      calc ∑ u₁ : Fin n, |T u₁ j| * bInf ^ s *
            ∑ u ∈ univ.filter (fun u : Fin (s + 1) → Fin n => u 0 = u₁), dB s u
          ≤ ∑ u₁ : Fin n, |T u₁ j| * bInf ^ s * Mt (s + 1) :=
            sum_le_sum fun u₁ _ => mul_le_mul_of_nonneg_left (hsum s u₁) (by positivity)
        _ = (∑ u₁ : Fin n, |T u₁ j|) * bInf ^ s * Mt (s + 1) := by rw [sum_mul, sum_mul]
        _ ≤ b1 * bInf ^ s * Mt (s + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcol j) (by positivity)) hMt0
        _ = bInf ^ s * b1 * Mt (s + 1) := by ring
    have htot : ∑ V ∈ A, ∑ v ∈ fib s V, S s v ≤ (s + 1) * (bInf ^ s * b1 * Mt (s + 1)) := by
      refine hstepA.trans ((sum_le_sum fun v _ => hstepB v).trans ?_)
      rw [sum_comm]
      refine (sum_le_sum fun p _ => hstepC p).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hfac : ((s + 1).factorial : ℝ) = (s + 1) * s.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
    calc z ^ (s + 1) / ((s + 1).factorial : ℝ) * ∑ V ∈ A, ∑ v ∈ fib s V, S s v
        ≤ z ^ (s + 1) / ((s + 1).factorial : ℝ) * ((s + 1) * (bInf ^ s * b1 * Mt (s + 1))) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = bInf ^ s * b1 * z ^ (s + 1) / (s.factorial : ℝ) * Mt (s + 1) := by
          rw [hfac]; field_simp

end DaughterAux

end RegularSampling.IM
