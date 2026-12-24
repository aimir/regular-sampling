/-
  M5: from a random LOOP program to an N-level program on the assembly's initial valuation.

  `lay a d` places variable `i` in register `i + 1` of `a + d + 1` registers, so the scratch registers start at
  `a + 1`. `vmProg p i₀ o` moves the input number from register 0 into variable `i₀`, runs `p`, and copies variable
  `o` into register 0. `vmProg_sim`: a `Sim` of `p`'s meaning against a target, with the variables bounded on its
  support, gives a `Sim` of `vmProg` from `nInit` (reading register 0) and a size bound on its results.
-/
import RegularSampling.Machine.RM.NRand
import RegularSampling.Machine.RM.NAssemble

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- The canonical layout: variable `i` in register `i + 1`. -/
def lay (a d : ℕ) : Fin a → Fin (a + d + 1) := fun i => ⟨i.val + 1, by omega⟩

theorem lay_inj (a d : ℕ) : Function.Injective (lay a d) := fun i j h => by
  simp only [lay, Fin.mk.injEq] at h; exact Fin.ext (by omega)

theorem lay_pos (a d : ℕ) (i : Fin a) : 0 < (lay a d i).val := by simp [lay]

theorem lay_lt (a d : ℕ) (i : Fin a) : (lay a d i).val < a + 1 := by simp [lay]

/-- The N-level program of a random LOOP program: input into `i₀`, run, output from `o`. -/
def vmProg {a : ℕ} (p : RS a) (i₀ o : Fin a) : NCode (a + p.depth + 1) :=
  .seq (N.copy (lay a p.depth i₀) 0) (.seq (N.set 0 0)
    (.seq (p.code (lay a p.depth) (a + 1)) (N.copy 0 (lay a p.depth o))))

/-- The initial variables: `X` in `i₀`, zero elsewhere. -/
def initVars {a : ℕ} (i₀ : Fin a) (X : ℕ) : Fin a → ℕ := Function.update 0 i₀ X

theorem prologue_eq {a d : ℕ} (i₀ : Fin a) (X : ℕ) :
    Function.update (Function.update (nInit (a + d) X) (lay a d i₀) (nInit (a + d) X 0)) 0 0 =
      put (lay a d) 0 (initVars i₀ X) := by
  have h0 : ∀ i, lay a d i ≠ 0 := fun i e => by have := lay_pos a d i; rw [e] at this; simp at this
  funext j
  by_cases hj0 : j = 0
  · subst hj0; rw [Function.update_self, put_apply_of _ _ h0]; rfl
  · rw [Function.update_of_ne hj0]
    by_cases hj : ∃ i, lay a d i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [put_apply (lay_inj a d)]
      by_cases hi : i = i₀
      · subst hi; simp [initVars, nInit]
      · rw [Function.update_of_ne (fun e => hi (lay_inj a d e))]
        simp [initVars, nInit, hi, h0 i]
    · rw [put_apply_of _ _ fun i e => hj ⟨i, e⟩, Function.update_of_ne fun e => hj ⟨i₀, e.symm⟩]
      simp [nInit, hj0]

/-- A refinement followed by a simulation is a simulation. -/
theorem RefC.toSim {α β γ : Type} {p : Rand α} {q : Rand β} {F : β → α} {c : ℝ≥0∞} (h : RefC p q F c 0)
    (f : α → γ) {P : Rand γ} {K : ℝ≥0∞} {e : ℕ} (hsim : Sim q (fun b => f (F b)) P K e) : Sim p f P (c + K) e := by
  refine ⟨fun G => by rw [h.1 (fun a => G (f a))]; exact hsim.1 G, ?_⟩
  calc p.cost 0 ≤ c + q.cost 0 := h.2
    _ ≤ c + K * (P.cost e + 1) := add_le_add le_rfl hsim.2
    _ ≤ c * (P.cost e + 1) + K * (P.cost e + 1) := by
        gcongr; exact le_mul_of_one_le_right' le_add_self
    _ = (c + K) * (P.cost e + 1) := by ring

/-- Binding with `pure` changes nothing. -/
theorem RefC.of_bind_pure {α β : Type} {p : Rand α} {q : Rand β} {F : β → α} {c : ℝ≥0∞} {e : ℕ}
    (h : RefC p (Rand.bind q Rand.pure) F c e) : RefC p q F c e := by
  refine ⟨fun G => by rw [h.1 G, tsum_bind]; simp_rw [tsum_rpure], ?_⟩
  have := h.2
  rw [cost_bind] at this
  simpa [cost_pure] using this

/-- **The bridge**: a simulation by a random LOOP program's meaning gives one by `vmProg` from `nInit`. -/
theorem vmProg_sim {a : ℕ} (p : RS a) (i₀ o : Fin a) {β : Type} (out : ℕ → β) (X : ℕ) (P : Rand β) (K : ℝ≥0∞)
    (e M : ℕ) (hsim : Sim (p.den (a + p.depth) 0 (initVars i₀ X)) (fun σ => out (σ o)) P K e)
    (hsz : ∀ σ, (p.den (a + p.depth) 0 (initVars i₀ X)).dist σ ≠ 0 → msz σ ≤ M) :
    Sim ((vmProg p i₀ o).aden (nInit (a + p.depth) X)) (fun ν => out (ν 0)) P
        (2 * opc (a + p.depth) (max (Nat.size X) 1) + opc (a + p.depth) M + K) e ∧
      ∀ ν, ((vmProg p i₀ o).aden (nInit (a + p.depth) X)).dist ν ≠ 0 → nsz ν ≤ (a + p.depth + 1) * (M + 1) := by
  set k := a + p.depth with hk
  set ρ := lay a p.depth with hρdef
  have hρ : Function.Injective ρ := lay_inj a p.depth
  have hρ0 : ∀ i, 0 < (ρ i).val := lay_pos a p.depth
  have hρt : ∀ i, (ρ i).val < a + 1 := lay_lt a p.depth
  have href := RS.ref hρ hρ0 0 0 p (a + 1) hρt (by omega) (by omega) (initVars i₀ X)
  -- the prologue
  set B₀ := max (Nat.size X) 1 with hB₀
  have hm₀ : msz (nInit k X) ≤ B₀ := msz_le_of _ _ fun j => by
    by_cases hj : j = 0
    · subst hj; simp [nInit, hB₀]
    · simp [nInit, hj]
  have g₁ := opAt (nCopyI (ρ i₀) 0) (Nat.zero_le B₀) hm₀
  have hm₁ : msz (Function.update (nInit k X) (ρ i₀) (nInit k X 0)) ≤ B₀ :=
    msz_update_le' hm₀ _ (by simp [nInit, hB₀])
  have g₂ := opAt (nSetI (k := k + 1) 0 0) (B := B₀) (by simp) hm₁
  rw [prologue_eq] at g₂
  -- the program and the epilogue
  set F : (Fin a → ℕ) → Val (k + 1) := fun σ => Function.update (put ρ 0 σ) 0 (σ o) with hF
  have hepi : ∀ σ, (p.den k 0 (initVars i₀ X)).dist σ ≠ 0 →
      RefC ((N.copy 0 (ρ o)).aden (put ρ 0 σ)) (Rand.pure σ) F (opc k M) 0 := fun σ hσ => by
    have := opAt (nCopyI (k := k + 1) 0 (ρ o)) (Nat.zero_le M) ((msz_put0 (ρ := ρ) σ).trans (hsz σ hσ))
    rw [put_apply hρ] at this
    exact RefC.pt this.1 this.2
  have hmain : RefC (Rand.bind ((p.code ρ (a + 1)).aden (put ρ 0 (initVars i₀ X))) (N.copy 0 (ρ o)).aden)
      (p.den k 0 (initVars i₀ X)) F (0 + opc k M) 0 :=
    RefC.of_bind_pure (RefC.bind (k₂ := Rand.pure) href hepi)
  have hall : RefC ((vmProg p i₀ o).aden (nInit k X)) (p.den k 0 (initVars i₀ X)) F
      (opc k B₀ + (opc k B₀ + (0 + opc k M))) 0 := by
    show RefC (Rand.bind ((N.copy (ρ i₀) 0).aden (nInit k X)) fun x => Rand.bind ((N.set 0 0).aden x)
      fun y => Rand.bind ((p.code ρ (a + 1)).aden y) (N.copy 0 (ρ o)).aden) _ _ _ 0
    exact RefC.pt_bind g₁.1 g₁.2 (RefC.pt_bind g₂.1 g₂.2 hmain)
  refine ⟨(RefC.toSim hall (fun ν => out (ν 0)) (by simpa [hF] using hsim)).mono ?_, fun ν hν => ?_⟩
  · calc (opc k B₀ : ℝ≥0∞) + (opc k B₀ + (0 + opc k M)) + K = 2 * opc k B₀ + opc k M + K := by ring
      _ ≤ _ := le_rfl
  · obtain ⟨σ, hσ, rfl⟩ := RefC.supp hall hν
    have hm : msz (F σ) ≤ M := msz_update_le' ((msz_put0 σ).trans (hsz σ hσ)) _
      ((size_le_msz σ o).trans (hsz σ hσ))
    exact (nsz_le_msz _).trans (Nat.mul_le_mul_left _ (by omega))

end

end RM

end RegularSampling
