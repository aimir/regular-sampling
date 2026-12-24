/-
  M5: implementing `Rand` programs by the meanings of random LOOP programs.

  * `Impl.iter`: iterations implement iterations through injective state maps.
  * `Impl.comp_ref`: a refinement followed by an implementation (used for renamed components).
  * `RS.impl_loop`: a random LOOP loop, entered at an encoded state, implements `Rand.iter s body` when each run of
    the loop body (and the re-evaluation of the condition) implements one step of `body`, through encodings of the
    continuing and the exit states that the condition tells apart.
  * Rules for deterministic blocks and coins.
-/
import RegularSampling.Machine.RM.NRename
import RegularSampling.Machine.RM.NLib

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Impl

variable {α β γ δ : Type} {e : ℕ}

/-- **Iterations**, through injective state maps. Every step of the implemented iteration must cost at least its
probability of continuing. -/
theorem iter {S T : Type} (b₁ : S → Rand (S ⊕ α)) (b₂ : T → Rand (T ⊕ β)) (F : T → S) (F' : β → α)
    (fi : S → T) (hfi : ∀ t, fi (F t) = t) (fi' : α → β) (hfi' : ∀ c, fi' (F' c) = c) (K : ℝ≥0∞)
    (hstep : ∀ t, Impl (b₁ (F t)) (b₂ t) (Sum.map F F') K e)
    (hcont : ∀ t, ∑' t', (b₂ t).dist (.inl t') ≤ (b₂ t).cost e) (t₀ : T) :
    Impl (Rand.iter (F t₀) b₁) (Rand.iter t₀ b₂) F' (2 * K) e := by
  let Inv : S → Prop := fun s => ∃ t, s = F t
  have hsim : ∀ s, Inv s → Sim (b₁ s) (Sum.map fi fi') (b₂ (fi s)) K e := by
    rintro s ⟨t, rfl⟩
    refine ⟨fun G => ?_, by rw [hfi]; exact (hstep t).2⟩
    rw [(hstep t).1 (fun z => G (Sum.map fi fi' z)), hfi]
    refine tsum_congr fun w => ?_
    rcases w with w | w <;> simp [hfi, hfi']
  have hinv : ∀ s, Inv s → ∀ s', (b₁ s).dist (.inl s') ≠ 0 → Inv s' := by
    rintro s ⟨t, rfl⟩ s' hs'
    obtain ⟨w, -, hw⟩ := (hstep t).supp hs'
    rcases w with w | w
    · exact ⟨w, by simpa using hw⟩
    · simp at hw
  have h := Sim.iter b₁ b₂ fi fi' Inv K hsim hinv hcont (F t₀) ⟨t₀, rfl⟩
  rw [hfi] at h
  refine Sim.toImpl h F' fun a ha => ?_
  have hsupp := iterLim_supp (fun s z => (b₁ s).dist z) Inv (fun y => ∃ c, y = F' c) (by
    rintro x ⟨t, rfl⟩ z hz
    obtain ⟨w, -, hw⟩ := (hstep t).supp hz
    subst hw
    rcases w with w | w
    · exact ⟨w, rfl⟩
    · exact ⟨w, rfl⟩) (F t₀) ⟨t₀, rfl⟩ a (by rwa [dist_iter] at ha)
  obtain ⟨c, rfl⟩ := hsupp
  rw [hfi']

/-- A refinement (cost compared at exponent 0) followed by an implementation. -/
theorem comp_ref {p : Rand α} {q : Rand β} {r : Rand γ} {F : β → α} {G : γ → β} {K : ℝ≥0∞} (h₁ : RefC p q F 0 0)
    (h₂ : Impl q r G K e) : Impl p r (fun c => F (G c)) K e := by
  refine ⟨fun H => by rw [h₁.1 H, h₂.1 (fun b => H (F b))], ?_⟩
  calc p.cost 0 ≤ 0 + q.cost 0 := h₁.2
    _ = q.cost 0 := zero_add _
    _ ≤ K * (r.cost e + 1) := h₂.2

/-- Mapping the implementing side. -/
theorem map_left {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) (f : α → γ) :
    Impl (Rand.map f p) q (fun b => f (F b)) K e := by
  refine ⟨fun G => by rw [tsum_rmap, h.1], ?_⟩
  simp only [Rand.map, cost_bind, cost_pure, mul_zero, tsum_zero, add_zero]
  exact h.2

/-- A work on the implementing side, paid by the constant. -/
theorem work_left {p : Unit → Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl (p ()) q F K e) (w : ℕ)
    {K' : ℝ≥0∞} (hw : (w : ℝ≥0∞) ≤ K') : Impl (Rand.bind (Rand.work w 0) p) q F (K' + K) e := by
  refine ⟨fun G => by rw [tsum_work, h.1], ?_⟩
  rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul]
  simp only [zero_add, one_pow, mul_one]
  calc (w : ℝ≥0∞) + (p ()).cost 0 ≤ K' * 1 + K * (q.cost e + 1) := add_le_add (by simpa using hw) h.2
    _ ≤ K' * (q.cost e + 1) + K * (q.cost e + 1) := by gcongr; exact le_add_self
    _ = (K' + K) * (q.cost e + 1) := by ring

end Impl

/-! ### Delayed iterations as implementations -/

theorem dist_delay_inl_le {S β : Type} (body : S → Rand (S ⊕ β)) (e : ℕ) (hcost : ∀ s, 1 ≤ (body s).cost e) :
    ∀ t, ∑' t', (delayBody body t).dist (.inl t') ≤ (delayBody body t).cost e := by
  classical
  intro t
  cases t with
  | inl s =>
    simp only [delayBody]
    rw [cost_map]
    refine le_trans ?_ (hcost s)
    have : ∀ t' : S ⊕ β, (Rand.map (Sum.inl : S ⊕ β → (S ⊕ β) ⊕ β) (body s)).dist (Sum.inl t') =
        (body s).dist t' := by
      intro t'
      rw [dist_map_eq, tsum_eq_single t' (fun x hx => by simp [hx])]
      simp
    simp_rw [this]
    exact mass_le_one _
  | inr b =>
    simp only [delayBody]
    rw [cost_pure]
    simp [dist_pure_ne]

/-! ### Loops of random LOOP programs -/

section Loop

variable {a : ℕ} {e : ℕ}

/-- **Loops implement iterations.** The loop `while c do p`, entered at `E s₀`, implements `iter s₀ body` through
`Eout`, when `c` holds exactly at the continuing states `E s` and fails at the exit states `Eout b`, the run of `p`
followed by the condition's re-evaluation implements `body s` through `Sum.elim E Eout`, the test overheads are
paid (`K₀` per step and `K₁` at exit), and each step of `body` costs at least one. -/
theorem RS.impl_loop {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ K₁ : ℝ≥0∞)
    (hstep : ∀ s, Impl (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ =>
      Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (hovOut : ∀ b, (2 * opc k (bitsE b₀ c (Eout b)) : ℝ≥0∞) ≤ K₁)
    (hcost : ∀ s, 1 ≤ (body s).cost e) (s₀ : S) :
    Impl (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))) (Rand.iter s₀ body) Eout
      (2 * (K + K₀ + K₁)) e := by
  classical
  let F : S ⊕ β → Fin a → ℕ := Sum.elim E Eout
  let fi : (Fin a → ℕ) → S ⊕ β := fun σ => if c.eval σ ≠ 0 then .inl (dE σ) else .inr (dOut σ)
  have hfi : ∀ x, fi (F x) = x := by
    intro x
    rcases x with s | b
    · simp [fi, F, hcE s, hdE]
    · simp [fi, F, hcOut b, hdOut]
  have hin : ∀ s, Impl (loopBodyD k b₀ c (p.den k b₀) (E s)) (delayBody body (.inl s)) (Sum.map F Eout)
      (K + K₀ + K₁) e := by
    intro s
    unfold loopBodyD
    rw [if_pos (hcE s)]
    refine ⟨fun G => ?_, ?_⟩
    · rw [tsum_work, delayBody, tsum_rmap, tsum_rmap]
      rw [(hstep s).1 (fun z => G (.inl z))]
      refine tsum_congr fun w => ?_
      rcases w with w | w <;> rfl
    · rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, delayBody, cost_map, cost_map]
      simp only [zero_add, one_pow, mul_one]
      calc ((2 * opc k (bitsE b₀ c (E s)) : ℕ) : ℝ≥0∞) + (Rand.bind (p.den k b₀ (E s)) fun σ' =>
            Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0
          ≤ K₀ * ((body s).cost e + 1) + K * ((body s).cost e + 1) := by
            gcongr
            · exact_mod_cast hov s
            · exact (hstep s).2
        _ ≤ (K + K₀ + K₁) * ((body s).cost e + 1) := by
            rw [add_mul, add_mul, add_comm (K * _)]
            exact le_self_add
  have hout : ∀ b, Impl (loopBodyD k b₀ c (p.den k b₀) (Eout b)) (delayBody body (.inr b)) (Sum.map F Eout)
      (K + K₀ + K₁) e := by
    intro b
    unfold loopBodyD
    rw [if_neg (by simp [hcOut b])]
    refine ⟨fun G => by rw [tsum_work, delayBody, tsum_rpure, tsum_rpure]; rfl, ?_⟩
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, delayBody, cost_pure, cost_pure]
    simp only [zero_add, one_pow, mul_one, add_zero]
    calc ((2 * opc k (bitsE b₀ c (Eout b)) : ℕ) : ℝ≥0∞) ≤ K₁ := by exact_mod_cast hovOut b
      _ ≤ K + K₀ + K₁ := le_add_self
  have hstep' : ∀ x : S ⊕ β, Impl (loopBodyD k b₀ c (p.den k b₀) (F x)) (delayBody body x) (Sum.map F Eout)
      (K + K₀ + K₁) e := fun x => match x with
    | .inl s => hin s
    | .inr b => hout b
  have h := Impl.iter (loopBodyD k b₀ c (p.den k b₀)) (delayBody body) F Eout fi hfi dOut hdOut _ hstep'
    (dist_delay_inl_le body e hcost) (.inl s₀)
  change Impl (Rand.iter (E s₀) _) _ _ _ _ at h
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G]
    exact tsum_congr fun b => by rw [dist_iter_delay]
  · rw [← cost_iter_delay body e s₀]; exact h.2

end Loop

/-! ### Deterministic blocks and coins -/

section Basic

variable {a : ℕ} {α : Type} {e : ℕ}

/-- A deterministic block implements a point mass. -/
theorem RS.impl_det_pure (k b₀ : ℕ) (s : LS a) (σ : Fin a → ℕ) {x : α} {F : α → Fin a → ℕ}
    (hx : F x = s.exec σ) {K : ℝ≥0∞} (hK : (s.steps σ * opc k (bitsS b₀ s σ) : ℝ≥0∞) ≤ K) :
    Impl ((RS.det s).den k b₀ σ) (Rand.pure x) F K e := by
  refine ⟨fun G => by rw [RS.den, tsum_work, tsum_rpure, tsum_rpure, hx], ?_⟩
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure, cost_pure]
  simp only [zero_add, pow_zero, mul_one, add_zero]
  exact_mod_cast hK

/-- A coin implements a fair coin. -/
theorem RS.impl_coin (k b₀ : ℕ) (i : Fin a) (σ : Fin a → ℕ) {K : ℝ≥0∞}
    (hK : (coinC k (max b₀ (msz σ)) : ℝ≥0∞) ≤ K) :
    Impl ((RS.coin i).den k b₀ σ) Rand.coin (fun b => Function.update σ i b.toNat) (K + 1) e := by
  refine ⟨fun G => by rw [RS.den, tsum_work, tsum_coin, tsum_rpure, tsum_rpure, tsum_fintype, Fintype.sum_bool,
    dist_coin, dist_coin, add_comm], ?_⟩
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_bind, cost_coin, cost_coin]
  simp only [zero_add, pow_zero, mul_one, cost_pure, mul_zero, tsum_zero, add_zero]
  calc ((coinC k (max b₀ (msz σ)) : ℕ) : ℝ≥0∞) + 1 ≤ K + 1 := by gcongr
    _ ≤ (K + 1) * (1 + 1) := by
        rw [mul_add, mul_one]; exact le_self_add

end Basic

end

end RM

end RegularSampling
