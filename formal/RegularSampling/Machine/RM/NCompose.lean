/-
  M5: composing implementations. `Impl.bind'`: if `P` implements `q₁` and, from every reachable encoded state,
  `P₂` implements `q₂ x`, then `P >>= P₂` implements `q₁ >>= q₂` with the sum of the constants. `Impl.rename`: a
  renamed random LOOP program implements what the original implements, at the ambient bound of the outer state.
-/
import RegularSampling.Machine.RM.NLoopCost
import RegularSampling.Prob.Inflate

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Impl

variable {α β γ δ : Type} {e : ℕ}

/-- **Sequencing implementations.** -/
theorem bind' {P : Rand α} {P₂ : α → Rand β} {q₁ : Rand γ} {q₂ : γ → Rand δ} {F₁ : γ → α} {F₂ : δ → β}
    {K₁ K₂ : ℝ≥0∞} (h₁ : Impl P q₁ F₁ K₁ e) (h₂ : ∀ x, q₁.dist x ≠ 0 → Impl (P₂ (F₁ x)) (q₂ x) F₂ K₂ e) :
    Impl (Rand.bind P P₂) (Rand.bind q₁ q₂) F₂ (K₁ + K₂) e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind, h₁.1 (fun σ => ∑' y, (P₂ σ).dist y * G y), tsum_bind]
    refine tsum_congr fun x => ?_
    by_cases hx : q₁.dist x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [(h₂ x hx).1 G]
  · rw [cost_bind, cost_bind, h₁.1 (fun σ => (P₂ σ).cost 0)]
    have hs : ∑' x, q₁.dist x * (P₂ (F₁ x)).cost 0 ≤ ∑' x, q₁.dist x * (K₂ * ((q₂ x).cost e + 1)) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : q₁.dist x = 0
      · rw [hx, zero_mul, zero_mul]
      · gcongr; exact (h₂ x hx).2
    have hm : ∑' x, q₁.dist x ≤ 1 := tsum_dist_le_one q₁
    have hs2 : ∑' x, q₁.dist x * (K₂ * ((q₂ x).cost e + 1)) ≤
        K₂ * (∑' x, q₁.dist x * (q₂ x).cost e + 1) := by
      calc ∑' x, q₁.dist x * (K₂ * ((q₂ x).cost e + 1))
          = K₂ * (∑' x, q₁.dist x * (q₂ x).cost e + ∑' x, q₁.dist x) := by
            rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun x => by ring
        _ ≤ K₂ * (∑' x, q₁.dist x * (q₂ x).cost e + 1) := by gcongr
    calc P.cost 0 + ∑' x, q₁.dist x * (P₂ (F₁ x)).cost 0
        ≤ K₁ * (q₁.cost e + 1) + K₂ * (∑' x, q₁.dist x * (q₂ x).cost e + 1) := add_le_add h₁.2 (hs.trans hs2)
      _ ≤ (K₁ + K₂) * (q₁.cost e + ∑' x, q₁.dist x * (q₂ x).cost e + 1) := by
          rw [add_mul]
          gcongr
          · exact le_self_add
          · exact le_add_self

/-- A point-mass step followed by an implementation. -/
theorem pt_left {P : Rand α} {P₂ : α → Rand β} {q : Rand γ} {F : γ → β} {a : α} {K : ℝ≥0∞} {c : ℝ≥0∞}
    (hP : ∀ G : α → ℝ≥0∞, ∑' x, P.dist x * G x = G a) (hc : P.cost 0 ≤ c) (h : Impl (P₂ a) q F K e) :
    Impl (Rand.bind P P₂) q F (c + K) e := by
  refine ⟨fun G => by rw [tsum_bind, hP (fun σ => ∑' y, (P₂ σ).dist y * G y), h.1 G], ?_⟩
  rw [cost_bind, hP (fun σ => (P₂ σ).cost 0)]
  calc P.cost 0 + (P₂ a).cost 0 ≤ c * 1 + K * (q.cost e + 1) := add_le_add (by simpa using hc) h.2
    _ ≤ c * (q.cost e + 1) + K * (q.cost e + 1) := by gcongr; exact le_add_self
    _ = (c + K) * (q.cost e + 1) := by ring

/-- **An implementation of `q` is one of `inflate a q`** once `(a + 1)^c` is in the constant, `q` costs at least `1`
and the size exponent leaves room for `c`. -/
theorem inflate_right {P : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} {a c e₀ e : ℕ}
    (h : Impl P q F (K * (((a + 1) ^ c : ℕ) : ℝ≥0∞)) e₀) (hce : c + e₀ ≤ e) (h1 : 1 ≤ q.cost e₀) :
    Impl P (inflate a q) F (2 * K) e := by
  refine ⟨fun G => by rw [h.1 G]; exact tsum_congr fun b => by rw [dist_inflate], ?_⟩
  have hge : (((a + 1) ^ c : ℕ) : ℝ≥0∞) * q.cost e₀ ≤ (inflate a q).cost e := by
    refine le_trans ?_ (cost_inflate_ge e c a (by omega) q)
    gcongr
    exact cost_mono_exp (by omega) q
  calc P.cost 0 ≤ K * (((a + 1) ^ c : ℕ) : ℝ≥0∞) * (q.cost e₀ + 1) := h.2
    _ ≤ K * (((a + 1) ^ c : ℕ) : ℝ≥0∞) * (q.cost e₀ + q.cost e₀) := by gcongr
    _ = 2 * K * ((((a + 1) ^ c : ℕ) : ℝ≥0∞) * q.cost e₀) := by ring
    _ ≤ 2 * K * ((inflate a q).cost e + 1) := by gcongr; exact hge.trans le_self_add

/-- **Extra declared work on the implemented side** only weakens a bound. -/
theorem work_right {P : Rand α} {q : Unit → Rand β} {F : β → α} {K : ℝ≥0∞} (c s : ℕ)
    (h : Impl P (q ()) F K e) : Impl P (Rand.bind (Rand.work c s) q) F K e := by
  refine ⟨fun G => by rw [h.1 G, tsum_work], ?_⟩
  refine h.2.trans ?_
  gcongr
  rw [cost_bind, tsum_unit, dist_work, one_mul]
  exact le_add_self

/-- A larger constant. -/
theorem mono_K {P : Rand α} {q : Rand β} {F : β → α} {K K' : ℝ≥0∞} (h : Impl P q F K e) (hK : K ≤ K') :
    Impl P q F K' e := ⟨h.1, h.2.trans (by gcongr)⟩

/-- **An implementation followed by a test** (declared work `c σ'` on the result), paid by a constant. -/
theorem bind_test {P : Rand α} {q : Rand β} {F : β → α} {K c' : ℝ≥0∞} (h : Impl P q F K e) (c : α → ℕ)
    (hc : ∀ x, q.dist x ≠ 0 → (c (F x) : ℝ≥0∞) ≤ c') :
    Impl (Rand.bind P fun σ' => Rand.bind (Rand.work (c σ') 0) fun _ => Rand.pure σ') q F (K + c') e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind]
    simp_rw [tsum_work, tsum_rpure]
    exact h.1 G
  · rw [cost_bind]
    have e1 : ∀ σ', (Rand.bind (Rand.work (c σ') 0) fun _ => Rand.pure σ').cost 0 = (c σ' : ℝ≥0∞) := by
      intro σ'; rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]; simp
    simp_rw [e1]
    rw [h.1 (fun σ' => (c σ' : ℝ≥0∞))]
    have hs : ∑' x, q.dist x * (c (F x) : ℝ≥0∞) ≤ c' := tsum_le_of_supp' q _ c' hc
    calc P.cost 0 + ∑' x, q.dist x * (c (F x) : ℝ≥0∞) ≤ K * (q.cost e + 1) + c' * 1 := by
          rw [mul_one]; exact add_le_add h.2 hs
      _ ≤ K * (q.cost e + 1) + c' * (q.cost e + 1) := by gcongr; exact le_add_self
      _ = (K + c') * (q.cost e + 1) := by ring

end Impl

section Rename

variable {a b : ℕ} {f : Fin a → Fin b}

/-- **A renamed program** implements what the original implements, at the outer ambient bound. -/
theorem Impl.rename {α : Type} (hf : Function.Injective f) (k b₀ : ℕ) (p : RS a) (τ : Fin b → ℕ) {q : Rand α}
    {F : α → Fin a → ℕ} {K : ℝ≥0∞} {e : ℕ} (h : Impl (p.den k (max b₀ (mszOut f τ)) (τ ∘ f)) q F K e) :
    Impl ((p.rename f).den k b₀ τ) q (fun x => merge f τ (F x)) K e :=
  Impl.comp_ref (RS.den_rename hf k 0 p b₀ τ) h

end Rename

end

end RM

end RegularSampling
