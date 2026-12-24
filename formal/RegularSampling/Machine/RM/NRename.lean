/-
  M5: renaming the variables of LOOP and random LOOP programs along an injection `f : Fin a → Fin b`.

  `merge f τ σ` is `τ` with the variables in the image of `f` replaced by `σ`. A renamed program runs the original
  program on `τ ∘ f` and keeps the other variables (`LS.exec_rename`). Its meaning has the law of the original
  meaning pushed forward by `merge f τ`, at most its cost when the bits of the other variables are counted in the
  ambient bound (`RS.den_rename`).
-/
import RegularSampling.Machine.RM.NRand

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

section Merge

variable {a b : ℕ}

open Classical in
/-- `τ` with the variables `f i` replaced by `σ i`. -/
def merge (f : Fin a → Fin b) (τ : Fin b → ℕ) (σ : Fin a → ℕ) : Fin b → ℕ := fun j =>
  if h : ∃ i, f i = j then σ h.choose else τ j

variable {f : Fin a → Fin b}

theorem merge_apply (hf : Function.Injective f) (τ : Fin b → ℕ) (σ : Fin a → ℕ) (i : Fin a) :
    merge f τ σ (f i) = σ i := by
  have h : ∃ i', f i' = f i := ⟨i, rfl⟩
  simp only [merge, dif_pos h]
  rw [hf h.choose_spec]

theorem merge_apply_of (τ : Fin b → ℕ) (σ : Fin a → ℕ) {j : Fin b} (hj : ∀ i, f i ≠ j) : merge f τ σ j = τ j := by
  simp only [merge]
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hj i hi

theorem merge_comp (hf : Function.Injective f) (τ : Fin b → ℕ) (σ : Fin a → ℕ) : merge f τ σ ∘ f = σ :=
  funext fun i => merge_apply hf τ σ i

theorem merge_self (hf : Function.Injective f) (τ : Fin b → ℕ) : merge f τ (τ ∘ f) = τ := by
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h; rw [merge_apply hf]; rfl
  · exact merge_apply_of _ _ fun i hi => h ⟨i, hi⟩

theorem merge_merge (τ : Fin b → ℕ) (σ σ' : Fin a → ℕ) : merge f (merge f τ σ) σ' = merge f τ σ' := by
  funext j
  by_cases h : ∃ i, f i = j
  · simp only [merge, dif_pos h]
  · have h' : ∀ i, f i ≠ j := fun i hi => h ⟨i, hi⟩
    rw [merge_apply_of _ _ h', merge_apply_of _ _ h', merge_apply_of _ _ h']

theorem merge_merge' (τ : Fin b → ℕ) (σ : Fin a → ℕ) : merge f (merge f τ σ) = merge f τ :=
  funext fun σ' => merge_merge τ σ σ'

theorem update_merge (hf : Function.Injective f) (τ : Fin b → ℕ) (σ : Fin a → ℕ) (i : Fin a) (x : ℕ) :
    Function.update (merge f τ σ) (f i) x = merge f τ (Function.update σ i x) := by
  funext j
  by_cases hj : ∃ i', f i' = j
  · obtain ⟨i', rfl⟩ := hj
    rw [merge_apply hf]
    by_cases hii : i' = i
    · subst hii; simp
    · rw [Function.update_of_ne (fun e => hii (hf e)), merge_apply hf, Function.update_of_ne hii]
  · have hj' : ∀ i', f i' ≠ j := fun i' hi => hj ⟨i', hi⟩
    rw [merge_apply_of _ _ hj', Function.update_of_ne (Ne.symm (hj' i)), merge_apply_of _ _ hj']

theorem merge_injective (hf : Function.Injective f) (τ : Fin b → ℕ) : Function.Injective (merge f τ) :=
  fun σ σ' h => by rw [← merge_comp hf τ σ, h, merge_comp hf]

open Classical in
/-- The largest bit size of the variables outside the image of `f`. -/
def mszOut (f : Fin a → Fin b) (τ : Fin b → ℕ) : ℕ :=
  Finset.univ.sup fun j => if ∃ i, f i = j then 0 else Nat.size (τ j)

theorem mszOut_merge (τ : Fin b → ℕ) (σ : Fin a → ℕ) : mszOut f (merge f τ σ) = mszOut f τ := by
  unfold mszOut
  congr 1
  funext j
  split_ifs with h
  · rfl
  · rw [merge_apply_of _ _ fun i hi => h ⟨i, hi⟩]

theorem mszOut_le_msz (τ : Fin b → ℕ) : mszOut f τ ≤ msz τ := by
  classical
  refine Finset.sup_le fun j _ => ?_
  split_ifs
  · exact Nat.zero_le _
  · exact size_le_msz τ j

theorem msz_le_out (hf : Function.Injective f) (τ : Fin b → ℕ) : msz τ ≤ max (msz (τ ∘ f)) (mszOut f τ) := by
  classical
  refine msz_le_of _ _ fun j => ?_
  by_cases h : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h
    exact le_max_of_le_left (size_le_msz (τ ∘ f) i)
  · refine le_max_of_le_right ?_
    have e : Nat.size (τ j) = (if ∃ i, f i = j then 0 else Nat.size (τ j)) := by simp [h]
    rw [e]
    exact Finset.le_sup (f := fun j => if ∃ i, f i = j then 0 else Nat.size (τ j)) (Finset.mem_univ j)

end Merge

/-! ### Renaming programs -/

namespace LE

variable {a b : ℕ}

/-- Rename the variables of an expression. -/
def rename (f : Fin a → Fin b) : LE a → LE b
  | var i => var (f i)
  | const c => const c
  | bin o x y => bin o (x.rename f) (y.rename f)

theorem eval_rename (f : Fin a → Fin b) (τ : Fin b → ℕ) : ∀ e : LE a, (e.rename f).eval τ = e.eval (τ ∘ f)
  | var _ => rfl
  | const _ => rfl
  | bin o x y => by simp only [rename, eval, eval_rename f τ x, eval_rename f τ y]

theorem steps_rename (f : Fin a → Fin b) : ∀ e : LE a, (e.rename f).steps = e.steps
  | var _ => rfl
  | const _ => rfl
  | bin _ x y => by simp only [rename, steps, steps_rename f x, steps_rename f y]

theorem depth_rename (f : Fin a → Fin b) : ∀ e : LE a, (e.rename f).depth = e.depth
  | var _ => rfl
  | const _ => rfl
  | bin _ x y => by simp only [rename, depth, depth_rename f x, depth_rename f y]

theorem mb_rename (f : Fin a → Fin b) (τ : Fin b → ℕ) : ∀ e : LE a, (e.rename f).mb τ = e.mb (τ ∘ f)
  | var _ => rfl
  | const _ => rfl
  | bin o x y => by simp only [rename, mb, mb_rename f τ x, mb_rename f τ y, eval_rename]

end LE

namespace LS

variable {a b : ℕ}

/-- Rename the variables of a statement. -/
def rename (f : Fin a → Fin b) : LS a → LS b
  | skip => skip
  | assign i e => assign (f i) (e.rename f)
  | seq s₁ s₂ => seq (s₁.rename f) (s₂.rename f)
  | ite c s₁ s₂ => ite (c.rename f) (s₁.rename f) (s₂.rename f)
  | rep n s => rep (n.rename f) (s.rename f)

variable {f : Fin a → Fin b}

theorem exec_rename' (hf : Function.Injective f) (s : LS a)
    (h : ∀ τ : Fin b → ℕ, (s.rename f).exec τ = merge f τ (s.exec (τ ∘ f))) :
    ∀ (m : ℕ) (τ : Fin b → ℕ), (s.rename f).exec^[m] τ = merge f τ ((s.exec)^[m] (τ ∘ f)) := by
  intro m
  induction m with
  | zero => intro τ; simp [merge_self hf]
  | succ m ih =>
    intro τ
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h τ, merge_comp hf, merge_merge]

theorem exec_rename (hf : Function.Injective f) :
    ∀ (s : LS a) (τ : Fin b → ℕ), (s.rename f).exec τ = merge f τ (s.exec (τ ∘ f))
  | skip, τ => by simp [rename, exec, merge_self hf]
  | assign i e, τ => by
    simp only [rename, exec, LE.eval_rename]
    rw [← update_merge hf, merge_self hf]
  | seq s₁ s₂, τ => by
    simp only [rename, exec]
    rw [exec_rename hf s₁ τ, exec_rename hf s₂, merge_comp hf, merge_merge]
  | ite c s₁ s₂, τ => by
    simp only [rename, exec, LE.eval_rename]
    split_ifs
    · exact exec_rename hf s₁ τ
    · exact exec_rename hf s₂ τ
  | rep n s, τ => by
    simp only [rename, exec, LE.eval_rename]
    exact exec_rename' hf s (exec_rename hf s) _ τ

theorem steps_rename (hf : Function.Injective f) :
    ∀ (s : LS a) (τ : Fin b → ℕ), (s.rename f).steps τ = s.steps (τ ∘ f)
  | skip, _ => rfl
  | assign _ e, _ => by simp only [rename, steps, LE.steps_rename]
  | seq s₁ s₂, τ => by
    simp only [rename, steps]
    rw [steps_rename hf s₁ τ, steps_rename hf s₂, exec_rename hf, merge_comp hf]
  | ite c s₁ s₂, τ => by
    simp only [rename, steps, LE.steps_rename, LE.eval_rename]
    split_ifs
    · rw [steps_rename hf s₁ τ]
    · rw [steps_rename hf s₂ τ]
  | rep n s, τ => by
    simp only [rename, steps, LE.steps_rename, LE.eval_rename]
    congr 1
    suffices ∀ m τ', repSteps (s.rename f).steps (s.rename f).exec m τ' = repSteps s.steps s.exec m (τ' ∘ f) from
      this _ τ
    intro m
    induction m with
    | zero => intro τ'; rfl
    | succ m ih =>
      intro τ'
      simp only [repSteps]
      rw [ih, steps_rename hf s τ', exec_rename hf, merge_comp hf]

theorem depth_rename : ∀ s : LS a, (s.rename f).depth = s.depth
  | skip => rfl
  | assign _ e => LE.depth_rename f e
  | seq s₁ s₂ => by simp only [rename, depth, depth_rename s₁, depth_rename s₂]
  | ite c s₁ s₂ => by simp only [rename, depth, LE.depth_rename, depth_rename s₁, depth_rename s₂]
  | rep n s => by simp only [rename, depth, LE.depth_rename, depth_rename s]

theorem mb_rename (hf : Function.Injective f) : ∀ (s : LS a) (τ : Fin b → ℕ), (s.rename f).mb τ = s.mb (τ ∘ f)
  | skip, _ => rfl
  | assign _ e, τ => LE.mb_rename f τ e
  | seq s₁ s₂, τ => by
    simp only [rename, mb]
    rw [mb_rename hf s₁ τ, mb_rename hf s₂, exec_rename hf, merge_comp hf]
  | ite c s₁ s₂, τ => by
    simp only [rename, mb, LE.mb_rename, LE.eval_rename]
    split_ifs
    · rw [mb_rename hf s₁ τ]
    · rw [mb_rename hf s₂ τ]
  | rep n s, τ => by
    simp only [rename, mb, LE.mb_rename, LE.eval_rename]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [exec_rename' hf s (exec_rename hf s) i τ, mb_rename hf s, merge_comp hf]

end LS

namespace RS

variable {a b : ℕ}

/-- Rename the variables of a random program. -/
def rename (f : Fin a → Fin b) : RS a → RS b
  | det s => det (s.rename f)
  | coin i => coin (f i)
  | seq p q => seq (p.rename f) (q.rename f)
  | ite c p q => ite (c.rename f) (p.rename f) (q.rename f)
  | loop c p => loop (c.rename f) (p.rename f)

theorem depth_rename (f : Fin a → Fin b) : ∀ p : RS a, (p.rename f).depth = p.depth
  | det s => LS.depth_rename s
  | coin _ => rfl
  | seq p q => by simp only [rename, depth, depth_rename f p, depth_rename f q]
  | ite c p q => by simp only [rename, depth, LE.depth_rename, depth_rename f p, depth_rename f q]
  | loop c p => by simp only [rename, depth, LE.depth_rename, depth_rename f p]

end RS

theorem opc_mono' {k B B' : ℕ} (h : B ≤ B') : opc k B ≤ opc k B' :=
  nK_mono (nA_le_of h) (Nat.mul_le_mul_left _ (by omega))

theorem coinC_mono {k M M' : ℕ} (h : M ≤ M') : coinC k M ≤ coinC k M' := by
  unfold coinC
  have h1 := U_mono (show (k + 1) * (M + 1) + 1 ≤ (k + 1) * (M' + 1) + 1 by
    have := Nat.mul_le_mul_left (k + 1) (show M + 1 ≤ M' + 1 by omega); omega)
  have h2 := nK_mono (le_refl (nA (k + 1) 0)) (show (k + 1) * (M + 1) + 2 ≤ (k + 1) * (M' + 1) + 2 by
    have := Nat.mul_le_mul_left (k + 1) (show M + 1 ≤ M' + 1 by omega); omega)
  omega

section DenRename

variable {a b : ℕ} {f : Fin a → Fin b}

theorem bitsE_rename (hf : Function.Injective f) (b₀ : ℕ) (c : LE a) (τ : Fin b → ℕ) :
    bitsE b₀ (c.rename f) τ ≤ bitsE (max b₀ (mszOut f τ)) c (τ ∘ f) := by
  have h := msz_le_out hf τ
  simp only [bitsE, LE.mb_rename]
  omega

theorem bitsS_rename (hf : Function.Injective f) (b₀ : ℕ) (s : LS a) (τ : Fin b → ℕ) :
    bitsS b₀ (s.rename f) τ ≤ bitsS (max b₀ (mszOut f τ)) s (τ ∘ f) := by
  have h := msz_le_out hf τ
  simp only [bitsS, LS.mb_rename hf]
  omega

theorem condC_rename (hf : Function.Injective f) (k b₀ : ℕ) (c : LE a) (τ : Fin b → ℕ) :
    condC k b₀ (c.rename f) τ ≤ condC k (max b₀ (mszOut f τ)) c (τ ∘ f) := by
  unfold condC
  rw [LE.steps_rename]
  exact Nat.mul_le_mul_left _ (opc_mono' (bitsE_rename hf b₀ c τ))

/-- One loop iteration under renaming. -/
theorem loopStep_rename (hf : Function.Injective f) (k e b₀ : ℕ) (c : LE a) (p : RS a) (τ : Fin b → ℕ)
    (hp : ∀ τ' : Fin b → ℕ, Ref ((p.rename f).den k b₀ τ') (p.den k (max b₀ (mszOut f τ')) (τ' ∘ f)) (merge f τ') e)
    (σ : Fin a → ℕ) :
    Ref (loopBodyD k b₀ (c.rename f) ((p.rename f).den k b₀) (merge f τ σ))
      (loopBodyD k (max b₀ (mszOut f τ)) c (p.den k (max b₀ (mszOut f τ))) σ) (Sum.map (merge f τ) (merge f τ)) e := by
  have hout : mszOut f (merge f τ σ) = mszOut f τ := mszOut_merge τ σ
  have hcomp : merge f τ σ ∘ f = σ := merge_comp hf τ σ
  have hc : (c.rename f).eval (merge f τ σ) = c.eval σ := by rw [LE.eval_rename, hcomp]
  have hw : 2 * opc k (bitsE b₀ (c.rename f) (merge f τ σ)) ≤ 2 * opc k (bitsE (max b₀ (mszOut f τ)) c σ) := by
    have := opc_mono' (k := k) (bitsE_rename hf b₀ c (merge f τ σ))
    rw [hout, hcomp] at this
    exact Nat.mul_le_mul_left 2 this
  unfold loopBodyD
  refine RefC.work2 (c := 0) ?_ (by rw [add_zero]; exact_mod_cast hw)
  rw [hc]
  by_cases hcv : c.eval σ ≠ 0
  · rw [if_pos hcv, if_pos hcv]
    refine RefC.map (f := Sum.inl) (g := Sum.inl) ?_ (fun _ => rfl)
    have hp' := hp (merge f τ σ)
    rw [hcomp, hout] at hp'
    have hk : ∀ σ' : Fin a → ℕ, Ref (Rand.bind (Rand.work (condC k b₀ (c.rename f) (merge f τ σ')) 0) fun _ =>
        Rand.pure (merge f τ σ'))
        (Rand.bind (Rand.work (condC k (max b₀ (mszOut f τ)) c σ') 0) fun _ => Rand.pure σ') (merge f τ) e := by
      intro σ'
      refine RefC.work2 (c := 0) (RefC.pt (fun G => by rw [tsum_rpure]) (by rw [cost_pure])) ?_
      rw [add_zero]
      have := condC_rename hf k b₀ c (merge f τ σ')
      rw [mszOut_merge, merge_comp hf] at this
      exact_mod_cast this
    have h := RefC.bind hp'
      (k₁ := fun τ' => Rand.bind (Rand.work (condC k b₀ (c.rename f) τ') 0) fun _ => Rand.pure τ')
      (k₂ := fun σ' => Rand.bind (Rand.work (condC k (max b₀ (mszOut f τ)) c σ') 0) fun _ => Rand.pure σ')
      (F' := merge f τ) (c' := 0) fun σ' _ => by
        show Ref (Rand.bind (Rand.work (condC k b₀ (c.rename f) (merge f (merge f τ σ) σ')) 0) fun _ =>
          Rand.pure (merge f (merge f τ σ) σ')) _ _ e
        rw [merge_merge]; exact hk σ'
    rwa [add_zero] at h
  · rw [if_neg hcv, if_neg hcv]
    exact RefC.pt (fun G => by rw [tsum_rpure]; rfl) (by rw [cost_pure])

/-- **Renaming a random program**: its meaning has the law of the original meaning pushed forward by `merge f τ`,
and at most its cost with the bits of the other variables as ambient bound. -/
theorem RS.den_rename (hf : Function.Injective f) (k : ℕ) (e : ℕ) :
    ∀ (p : RS a) (b₀ : ℕ) (τ : Fin b → ℕ),
      Ref ((p.rename f).den k b₀ τ) (p.den k (max b₀ (mszOut f τ)) (τ ∘ f)) (merge f τ) e
  | .det s, b₀, τ => by
    simp only [RS.rename, RS.den]
    refine RefC.work2 (c := 0) (RefC.pt (fun G => by rw [tsum_rpure, LS.exec_rename hf]) (by rw [cost_pure])) ?_
    rw [add_zero, LS.steps_rename hf]
    exact_mod_cast Nat.mul_le_mul_left _ (opc_mono' (bitsS_rename hf b₀ s τ))
  | .coin i, b₀, τ => by
    simp only [RS.rename, RS.den]
    refine RefC.work2 (c := 0) (RefC.coin fun bb => RefC.pt (fun G => by
      rw [tsum_rpure, ← update_merge hf, merge_self hf]) (by rw [cost_pure])) ?_
    rw [add_zero]
    have h := msz_le_out hf τ
    exact_mod_cast coinC_mono (by omega)
  | .seq p q, b₀, τ => by
    simp only [RS.rename, RS.den]
    have h := (RS.den_rename hf k e p b₀ τ).bind (F' := merge f τ) (c' := 0) fun σ _ => by
      have := RS.den_rename hf k e q b₀ (merge f τ σ)
      rwa [merge_comp hf, merge_merge', mszOut_merge] at this
    rwa [add_zero] at h
  | .ite c p q, b₀, τ => by
    simp only [RS.rename, RS.den, LE.eval_rename]
    refine RefC.work2 (c := 0) ?_ ?_
    · split_ifs
      · exact RS.den_rename hf k e p b₀ τ
      · exact RS.den_rename hf k e q b₀ τ
    · rw [add_zero]
      have h1 := condC_rename hf k b₀ c τ
      have h2 := opc_mono' (k := k) (bitsE_rename hf b₀ c τ)
      exact_mod_cast (by omega : condC k b₀ (c.rename f) τ + 2 * opc k (bitsE b₀ (c.rename f) τ) ≤
        condC k (max b₀ (mszOut f τ)) c (τ ∘ f) + 2 * opc k (bitsE (max b₀ (mszOut f τ)) c (τ ∘ f)))
  | .loop c p, b₀, τ => by
    simp only [RS.rename, RS.den]
    refine RefC.work2 (c := 0) ?_ (by rw [add_zero]; exact_mod_cast condC_rename hf k b₀ c τ)
    have := Ref.iter (fun ν => ν ∘ f) (merge_comp hf τ) (fun ν => ν ∘ f) (merge_comp hf τ)
      (loopStep_rename hf k e b₀ c p τ fun τ' => RS.den_rename hf k e p b₀ τ') (τ ∘ f)
    rwa [merge_self hf] at this

end DenRename

end

end RM

end RegularSampling
