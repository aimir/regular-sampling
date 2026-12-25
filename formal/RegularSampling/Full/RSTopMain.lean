/-
  M5, top level: the whole machine program around a node body.

  `topProg w NB` parses the input, runs the sampler loop, and complements the output when `n ≤ 2d`. Given the node
  body's specification and the exactness conditions, it simulates `Θ.sampler n d` (`top_sim`), with every reachable
  final state of at most `n² + 1` bits.
-/
import RegularSampling.Full.RSTopIO

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

variable (w : ℕ)

/-- **The machine program**: parse, sample, output. -/
def topProg (NB : RS (14 + w)) : RS (14 + w) := .seq (parseRS w) (.seq (samplerRS w NB) (.det (finishL w)))

/-- A point-mass prefix of bounded cost. -/
theorem Impl.pt_bind {α β γ : Type} {e : ℕ} {p : Rand α} {a₀ : α} {C : ℝ≥0∞}
    (hp : ∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = G a₀) (hc : p.cost 0 ≤ C) {k : α → Rand γ} {q : Rand β}
    {F : β → γ} {K : ℝ≥0∞} (h : Impl (k a₀) q F K e) : Impl (Rand.bind p k) q F (K + C) e := by
  refine ⟨fun G => by rw [tsum_bind, hp (fun a => ∑' y, (k a).dist y * G y), h.1 G], ?_⟩
  rw [cost_bind, hp (fun a => (k a).cost 0)]
  calc p.cost 0 + (k a₀).cost 0 ≤ C * 1 + K * (q.cost e + 1) := by rw [mul_one]; exact add_le_add hc h.2
    _ ≤ C * (q.cost e + 1) + K * (q.cost e + 1) := by gcongr; exact le_add_self
    _ = (K + C) * (q.cost e + 1) := by ring

/-- The sampler's support is in the root's subtree. -/
theorem sampler_supp {ν β : Type} [DecidableEq β] {T : ExpTree ν β} {P : NodePrograms ν β} {U : ν → ℝ≥0∞} {root : ν}
    (h : SARHyp T P U root) (hne : (T.leaves root).Nonempty) {b : β}
    (hb : (RegularSampling.sampler P root).dist b ≠ 0) : b ∈ T.leaves root := by
  classical
  by_contra hb'
  obtain ⟨-, hsum⟩ := sampler_uniform T P U root h hne
  have hm := mass_le_one (RegularSampling.sampler P root)
  unfold mass at hm
  have h1 : ∑ x ∈ insert b (T.leaves root), (RegularSampling.sampler P root).dist x ≤
      ∑' x, (RegularSampling.sampler P root).dist x := ENNReal.sum_le_tsum _
  rw [Finset.sum_insert hb', hsum] at h1
  have h2 : (RegularSampling.sampler P root).dist b + 1 ≤ 1 := h1.trans hm
  have h4 := ENNReal.lt_add_right ENNReal.one_ne_top hb
  rw [add_comm] at h4
  exact absurd h2 (not_le.2 h4)

theorem outOf_encA {n : ℕ} (H : Fin n → Fin n → Bool) : outOf n [Nat.bits (encA H)] = H := by
  funext i j
  simp only [outOf, List.headD_cons]
  rw [getD_eq_testBit, bitsVal_bits, Nat.testBit_eq_decide_div_mod_eq, encA_bit]
  cases H i j <;> simp

/-- The final state for an accepted graph `H`. -/
def finSt (n dd c : ℕ) (H : Fin n → Fin n → Bool) : Fin (14 + w) → ℕ := (finishL w).exec (exitSt w n dd c (some H))

theorem size_finSt_le (n dd c : ℕ) (hdd : dd ≤ n) (hc : c ≤ 1) (H : Fin n → Fin n → Bool) :
    ∀ j, Nat.size (finSt w n dd c H j) ≤ n * n + 1 := by
  unfold finSt
  rw [exec_finishL]
  split_ifs
  · refine size_topSt_le w _ _ (size_topR_le (size_le_sq le_rfl) (size_le_sq hdd) (size_zero_le _) (size_zero_le _)
      ?_ (size_zero_le _) (size_zero_le _) (size_one_le _ _ hc) (size_zero_le _) (size_zero_le _) (size_zero_le _)
      (size_zero_le _) (size_zero_le _) (size_zero_le _))
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans ((Nat.size_le.2 (offD_lt n (n * n))).trans (Nat.le_succ _))
  · exact size_exitSt_le w n dd c hdd hc (some H)

theorem dEff_le (n d : ℕ) (hne : (regAdj n d).Nonempty) : 2 * dEff n d ≤ n - 1 := by
  unfold dEff
  split_ifs with h
  · omega
  · omega

theorem regAdj_dEff (n d : ℕ) (hne : (regAdj n d).Nonempty) : (regAdj n (dEff n d)).Nonempty := by
  unfold dEff
  split_ifs with h
  · rw [← complAdj_regAdj n d hne] at hne; exact Finset.image_nonempty.1 hne
  · exact hne

/-- **The machine simulates SAR-FULL.** -/
theorem top_sim (Θ : FullParams) (e : ℕ) (NB : RS (14 + w)) (k : ℕ) (K : Polynomial ℕ)
    (hspec : Θ.NodeSpec e w NB k K) (hex : Θ.ExactAll) (n d : ℕ) (hne : (regAdj n d).Nonempty) :
    Sim ((topProg w NB).den k 0 (initVars (tR w 4) (bitsVal (inputCode n d)))) (fun σ => outOf n [Nat.bits (σ (tR w 4))])
      (Θ.sampler n d) (((KSamp k K n + (54 * (n * n) + 60) * opc k (2 * (n * n) + 10) +
        (n + d + 4) * (45 * opc k (n + d + 7)) : ℕ)) : ℝ≥0∞) e ∧
    ∀ σ, ((topProg w NB).den k 0 (initVars (tR w 4) (bitsVal (inputCode n d)))).dist σ ≠ 0 →
      msz σ ≤ n * n + 1 := by
  classical
  obtain ⟨dd, hdd⟩ : ∃ x, x = dEff n d := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x, x = cFlag n d := ⟨_, rfl⟩
  have hdd2 : 2 * dd ≤ n - 1 := hdd ▸ dEff_le n d hne
  have hddn : dd ≤ n := by omega
  have hc1 : c ≤ 1 := by rw [hc]; unfold cFlag; split_ifs <;> omega
  have hne' : (regAdj n dd).Nonempty := hdd ▸ regAdj_dEff n d hne
  have hS := Θ.exact_of_conds n dd (hex n dd hdd2 hne')
  have hs := sampler_impl Θ e w NB k K hspec hex n dd hdd2 hne' c hc1
  -- the output phase
  have hfin : ∀ H, (RegularSampling.sampler (Θ.programs n dd) (RegNode.root n)).dist H ≠ 0 →
      Impl ((RS.det (finishL w)).den k 0 (exitSt w n dd c (some H))) (Rand.pure H) (finSt w n dd c)
        (((54 * (n * n) + 60) * opc k (2 * (n * n) + 10) : ℕ) : ℝ≥0∞) e := fun H _ => by
    refine Impl.det_point (a₀ := finSt w n dd c H) (b₀ := H) (fun G => ?_) (fun G => tsum_rpure _ _) rfl
      (finish_cost w k n dd c H hddn hc1)
    rw [RS.den, tsum_work, tsum_rpure]; rfl
  have h2 := Impl.bind hs (k₁ := (RS.det (finishL w)).den k 0) (k₂ := fun H => Rand.pure H) (G' := finSt w n dd c) hfin
  have h3 := Impl.of_bind_pure (g := fun H => H) h2
  have hpl := parse_law w k n d
  have hpc := parse_cost w k n d
  rw [← hdd, ← hc] at hpl
  have h4 := Impl.pt_bind (k := fun σ => Rand.bind ((samplerRS w NB).den k 0 σ) ((RS.det (finishL w)).den k 0)) hpl hpc h3
  have e0 : (topProg w NB).den k 0 (initVars (tR w 4) (bitsVal (inputCode n d))) =
      Rand.bind ((parseRS w).den k 0 (initVars (tR w 4) (bitsVal (inputCode n d)))) fun σ =>
        Rand.bind ((samplerRS w NB).den k 0 σ) ((RS.det (finishL w)).den k 0) := rfl
  rw [e0]
  have hK : (KSamp k K n : ℝ≥0∞) + (((54 * (n * n) + 60) * opc k (2 * (n * n) + 10) : ℕ) : ℝ≥0∞) +
      (((n + d + 4) * (45 * opc k (n + d + 7)) : ℕ) : ℝ≥0∞) =
      (((KSamp k K n + (54 * (n * n) + 60) * opc k (2 * (n * n) + 10) +
        (n + d + 4) * (45 * opc k (n + d + 7)) : ℕ)) : ℝ≥0∞) := by push_cast; ring
  rw [hK] at h4
  have hleaves : (Θ.tree n dd).leaves (RegNode.root n) = regAdj n dd := completions_root n dd
  have hne'' : ((Θ.tree n dd).leaves (RegNode.root n)).Nonempty := hleaves ▸ hne'
  have hloop : ∀ H, (RegularSampling.sampler (Θ.programs n dd) (RegNode.root n)).dist H ≠ 0 → ∀ i, H i i = false := by
    intro H hH i
    have hm := sampler_supp hS hne'' hH
    rw [hleaves] at hm
    exact ((Finset.mem_filter.1 hm).2).2.1 i
  refine ⟨?_, fun σ hσ => ?_⟩
  · by_cases hcd : n ≤ 2 * d
    · have hc' : c = 1 := by rw [hc]; simp [cFlag, hcd]
      have hdd' : dd = n - 1 - d := by rw [hdd]; simp [dEff, hcd]
      have hsam : Θ.sampler n d = Rand.map complAdj (RegularSampling.sampler (Θ.programs n dd) (RegNode.root n)) := by
        rw [hdd']; simp [FullParams.sampler, hcd]
      rw [hsam]
      refine Impl.toSim_map h4 _ complAdj fun H hH => ?_
      simp only [Function.comp, finSt, exec_finishL, hc', ne_eq, one_ne_zero, not_false_eq_true, if_true, topSt_tR,
        topR_4]
      rw [offD_sub_encA H (hloop H hH), outOf_encA]
    · have hc' : c = 0 := by rw [hc]; simp [cFlag, hcd]
      have hdd' : dd = d := by rw [hdd]; simp [dEff, hcd]
      have hsam : Θ.sampler n d = RegularSampling.sampler (Θ.programs n dd) (RegNode.root n) := by
        rw [hdd']; simp [FullParams.sampler, hcd]
      rw [hsam]
      refine Impl.toSim h4 _ fun H _ => ?_
      simp only [finSt, exec_finishL, hc', ne_eq, not_true_eq_false, if_false, exitSt, topSt_tR, topR_4]
      exact outOf_encA H
  · obtain ⟨H, -, rfl⟩ := Impl.supp h4 hσ
    exact msz_le_of _ _ (size_finSt_le w n dd c hddn hc1 H)

end

end FullParams

end RegularSampling
