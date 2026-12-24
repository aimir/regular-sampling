/-
  M5, random LOOP components: Huber's walk (`Rand.huberWalk`), parametric in the base coin.

  Layout: 22 variables of Huber's own (`hv`), followed by the base coin's variables (`bvv`); states are
  `Fin.append h σ`. Huber's region is a record `hs` (constants `C = Cn/Cd`, `k = kn/kd`; geometric block with
  parameters `(Cn − Cd, Cn)`; position `i`; coins `hB, hG`; loop flag; result; scratch). A walk step runs the base
  coin (renamed), reads its output, runs the geometric draw (renamed), and branches (`walkPost`, as `walkBranch`).
-/
import RegularSampling.Machine.RM.RSGcd
import RegularSampling.Machine.RM.NCompose

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Layout: 22 Huber variables, then the base coin's -/

section Layout

variable (ab : ℕ)

/-- Huber's variables. -/
def hv : Fin 22 → Fin (22 + ab) := Fin.castAdd ab
/-- The base coin's variables. -/
def bvv : Fin ab → Fin (22 + ab) := Fin.natAdd 22

theorem hv_inj : Function.Injective (hv ab) := Fin.castAdd_injective _ _
theorem bvv_inj : Function.Injective (bvv ab) := Fin.natAdd_injective _ _

variable {ab}

theorem append_comp_hv (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) : Fin.append h σ ∘ hv ab = h := by
  funext j; simp [hv]
theorem append_comp_bvv (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) : Fin.append h σ ∘ bvv ab = σ := by
  funext j; simp [bvv]

theorem merge_hv (h h' : Fin 22 → ℕ) (σ : Fin ab → ℕ) : merge (hv ab) (Fin.append h σ) h' = Fin.append h' σ := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have : (Fin.castAdd ab i : Fin (22 + ab)) = hv ab i := rfl
    rw [this, merge_apply (hv_inj ab)]; simp [hv]
  · rw [merge_apply_of]
    · simp
    · intro i' e; exact absurd e (by simp [hv, Fin.ext_iff]; omega)

theorem merge_bvv (h : Fin 22 → ℕ) (σ σ' : Fin ab → ℕ) : merge (bvv ab) (Fin.append h σ) σ' = Fin.append h σ' := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [merge_apply_of]
    · simp
    · intro i' e; exact absurd e (by simp [bvv, Fin.ext_iff]; omega)
  · have : (Fin.natAdd 22 i : Fin (22 + ab)) = bvv ab i := rfl
    rw [this, merge_apply (bvv_inj ab)]; simp [bvv]

theorem update_append_hv (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) (j : Fin 22) (x : ℕ) :
    Function.update (Fin.append h σ) (hv ab j) x = Fin.append (Function.update h j x) σ := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · by_cases hij : i = j
    · subst hij; simp [hv]
    · rw [Function.update_of_ne (by simp [hv, Fin.ext_iff, Fin.val_ne_of_ne hij])]; simp [Function.update_of_ne hij]
  · rw [Function.update_of_ne (by simp [hv, Fin.ext_iff]; omega)]; simp

theorem update_append_bvv (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) (j : Fin ab) (x : ℕ) :
    Function.update (Fin.append h σ) (bvv ab j) x = Fin.append h (Function.update σ j x) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · rw [Function.update_of_ne (by simp [bvv, Fin.ext_iff]; omega)]; simp
  · by_cases hij : i = j
    · subst hij; simp [bvv]
    · rw [Function.update_of_ne (by simp [bvv, Fin.ext_iff, Fin.val_ne_of_ne hij])]; simp [Function.update_of_ne hij]

end Layout

/-! ### The walk step -/

/-- The geometric block sits in variables 0–10 of Huber's region. -/
def fG : Fin 11 → Fin 22 := fun i => ⟨i.val, by omega⟩

theorem fG_inj : Function.Injective fG := fun i j h => Fin.ext (by simpa [fG] using congrArg Fin.val h)

/-- `hG := g`, `g := 0`. -/
def wp1 : LS 22 := .seq (.assign 17 (.var 9)) (.assign 9 (.const 0))
/-- `tmp := i − 1 + (hB ? 0 : hG)`. -/
def wp2 : LS 22 := .ite (.var 16) (.assign 20 (.bin .sub (.var 11) (.const 1)))
  (.assign 20 (.bin .add (.bin .sub (.var 11) (.const 1)) (.var 17)))
/-- Exit at `0`, exit at `≥ k`, or continue. -/
def wp3 : LS 22 := .ite (.bin .lt (.var 20) (.const 1))
  (.seq (.assign 18 (.const 0)) (.seq (.assign 19 (.const 0)) (.assign 11 (.const 0))))
  (.ite (.bin .lt (.var 14) (.bin .add (.bin .mul (.var 20) (.var 15)) (.const 1)))
    (.seq (.assign 18 (.const 0)) (.seq (.assign 19 (.const 1)) (.assign 11 (.var 20))))
    (.assign 11 (.var 20)))
/-- Clear `hB, hG, tmp`. -/
def wp4 : LS 22 := .seq (.assign 16 (.const 0)) (.seq (.assign 17 (.const 0)) (.assign 20 (.const 0)))

/-- After the geometric draw: `hG := g`, `g := 0`, then the walk's branch. -/
def walkPost : LS 22 := .seq wp1 (.seq wp2 (.seq wp3 wp4))

variable {ab : ℕ}

/-- Read the base coin's output `o` into `hB`, and clear it. -/
def readB (o : Fin ab) : LS (22 + ab) :=
  .seq (.assign (hv ab 16) (.var (bvv ab o))) (.assign (bvv ab o) (.const 0))

/-- **One step of Huber's walk**: base coin, geometric draw, branch. -/
def walkStep (baseRS : RS ab) (o : Fin ab) : RS (22 + ab) :=
  .seq (baseRS.rename (bvv ab)) (.seq (.det (readB o))
    (.seq (geomRS.rename (hv ab ∘ fG)) (.det (walkPost.rename (hv ab)))))

/-- Huber's region as a record: constants `Cn, Cd, kn, kd`, the geometric draw `g`, position `i`, coins `hB, hG`,
loop flag `fl`, result `res` and scratch `tmp`. The geometric block holds `(Cn − Cd, Cn)` as its parameters. -/
def hs (Cn Cd kn kd g i hB hG fl res tmp : ℕ) : Fin 22 → ℕ :=
  ![Cn - Cd, Cn, 0, 0, 0, 0, 0, 0, 0, g, 0, i, Cn, Cd, kn, kd, hB, hG, fl, res, tmp, 0]

section HS
variable (Cn Cd kn kd g i hB hG fl res tmp x : ℕ)
@[simp] theorem hs9 : hs Cn Cd kn kd g i hB hG fl res tmp 9 = g := rfl
@[simp] theorem hs11 : hs Cn Cd kn kd g i hB hG fl res tmp 11 = i := rfl
@[simp] theorem hs14 : hs Cn Cd kn kd g i hB hG fl res tmp 14 = kn := rfl
@[simp] theorem hs15 : hs Cn Cd kn kd g i hB hG fl res tmp 15 = kd := rfl
@[simp] theorem hs16 : hs Cn Cd kn kd g i hB hG fl res tmp 16 = hB := rfl
@[simp] theorem hs17 : hs Cn Cd kn kd g i hB hG fl res tmp 17 = hG := rfl
@[simp] theorem hs20 : hs Cn Cd kn kd g i hB hG fl res tmp 20 = tmp := rfl
@[simp] theorem hs_u9 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 9 x = hs Cn Cd kn kd x i hB hG fl res tmp := by
  funext j; fin_cases j <;> rfl
@[simp] theorem hs_u11 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 11 x = hs Cn Cd kn kd g x hB hG fl res tmp := by
  funext j; fin_cases j <;> rfl
@[simp] theorem hs_u16 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 16 x = hs Cn Cd kn kd g i x hG fl res tmp := by
  funext j; fin_cases j <;> rfl
@[simp] theorem hs_u17 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 17 x = hs Cn Cd kn kd g i hB x fl res tmp := by
  funext j; fin_cases j <;> rfl
@[simp] theorem hs_u18 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 18 x = hs Cn Cd kn kd g i hB hG x res tmp := by
  funext j; fin_cases j <;> rfl
@[simp] theorem hs_u19 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 19 x = hs Cn Cd kn kd g i hB hG fl x tmp := by
  funext j; fin_cases j <;> rfl
@[simp] theorem hs_u20 : Function.update (hs Cn Cd kn kd g i hB hG fl res tmp) 20 x = hs Cn Cd kn kd g i hB hG fl res x := by
  funext j; fin_cases j <;> rfl
end HS

/-- Huber's region during a walk at position `i`, with loop flag and result. -/
def walkH (Cn Cd kn kd i fl res : ℕ) : Fin 22 → ℕ := hs Cn Cd kn kd 0 i 0 0 fl res 0

/-- The encoding of the walk's next state. -/
def walkEnc (Cn Cd kn kd : ℕ) : ℕ ⊕ Option ℕ → Fin 22 → ℕ
  | .inl i => walkH Cn Cd kn kd i 1 0
  | .inr none => walkH Cn Cd kn kd 0 0 0
  | .inr (some i) => walkH Cn Cd kn kd i 0 1

theorem exec_readB (o : Fin ab) (Cn Cd kn kd i : ℕ) (σ : Fin ab → ℕ) (B : Bool) (ho : σ o = 0) :
    (readB o).exec (Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σ o B.toNat)) =
      Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σ := by
  simp only [readB, LS.exec, LE.eval]
  have h1 : Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σ o B.toNat) (bvv ab o) = B.toNat := by
    simp [bvv]
  rw [h1, update_append_hv, update_append_bvv, Function.update_idem]
  have h2 : Function.update σ o 0 = σ := by rw [← ho]; exact Function.update_eq_self o σ
  rw [h2, walkH, hs_u16]

theorem hs_comp_fG (Cn Cd kn kd i hB : ℕ) : hs Cn Cd kn kd 0 i hB 0 1 0 0 ∘ fG = geomIn (Cn - Cd) Cn := by
  funext j; fin_cases j <;> rfl

theorem merge_fG (τ : Fin 22 → ℕ) (σ : Fin 11 → ℕ) (j : Fin 22) :
    merge fG τ σ j = if h : j.val < 11 then σ ⟨j.val, h⟩ else τ j := by
  split_ifs with h
  · obtain ⟨t, rfl⟩ : ∃ t : Fin 11, fG t = j := ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    rw [merge_apply fG_inj]; rfl
  · exact merge_apply_of _ _ (fun t e => h (by rw [← e]; simp [fG]))

theorem merge_walkG (Cn Cd kn kd i hB G : ℕ) :
    merge fG (hs Cn Cd kn kd 0 i hB 0 1 0 0) (geomOut (Cn - Cd) Cn G) = hs Cn Cd kn kd G i hB 0 1 0 0 := by
  funext j
  rw [merge_fG]
  fin_cases j <;> rfl

theorem exec_wp1 (Cn Cd kn kd G i hB : ℕ) :
    wp1.exec (hs Cn Cd kn kd G i hB 0 1 0 0) = hs Cn Cd kn kd 0 i hB G 1 0 0 := by
  simp only [wp1, LS.exec, LE.eval, hs9, hs_u17, hs_u9]

theorem exec_wp2 (Cn Cd kn kd G i : ℕ) (B : Bool) :
    wp2.exec (hs Cn Cd kn kd 0 i B.toNat G 1 0 0) =
      hs Cn Cd kn kd 0 i B.toNat G 1 0 (i - 1 + (if B then 0 else G)) := by
  cases B <;> simp [wp2, LS.exec, LE.eval, BOp.f]

theorem exec_wp3 (Cn Cd kn kd i hB hG t : ℕ) :
    wp3.exec (hs Cn Cd kn kd 0 i hB hG 1 0 t) =
      if t = 0 then hs Cn Cd kn kd 0 0 hB hG 0 0 t
      else if kn < t * kd + 1 then hs Cn Cd kn kd 0 t hB hG 0 1 t else hs Cn Cd kn kd 0 t hB hG 1 0 t := by
  by_cases h0 : t = 0
  · simp [wp3, LS.exec, LE.eval, BOp.f, h0]
  · by_cases h1 : kn < t * kd + 1
    · simp [wp3, LS.exec, LE.eval, BOp.f, h0, h1, Nat.lt_one_iff]
    · simp [wp3, LS.exec, LE.eval, BOp.f, h0, h1, Nat.lt_one_iff]

theorem exec_wp4 (Cn Cd kn kd i hB hG fl res t : ℕ) :
    wp4.exec (hs Cn Cd kn kd 0 i hB hG fl res t) = hs Cn Cd kn kd 0 i 0 0 fl res 0 := by
  simp only [wp4, LS.exec, LE.eval, hs_u16, hs_u17, hs_u20]

/-- The branch, as computed. -/
theorem exec_walkPost (Cn Cd kn kd i : ℕ) (B : Bool) (G : ℕ) (hkd : 0 < kd) :
    walkPost.exec (hs Cn Cd kn kd G i B.toNat 0 1 0 0) =
      walkEnc Cn Cd kn kd (walkBranch ((kn : ℚ) / kd) i B G) := by
  have hk : ∀ t : ℕ, (((kn : ℚ) / kd ≤ t) ↔ kn < t * kd + 1) := by
    intro t
    rw [div_le_iff₀ (by exact_mod_cast hkd)]
    constructor
    · intro h; have : kn ≤ t * kd := by exact_mod_cast h
      omega
    · intro h; exact_mod_cast (show kn ≤ t * kd by omega)
  simp only [walkPost, LS.exec]
  rw [exec_wp1, exec_wp2, exec_wp3]
  unfold walkBranch
  simp only []
  set t := i - 1 + (if B then 0 else G)
  by_cases h0 : t = 0
  · rw [if_pos h0, if_pos h0, exec_wp4]; rfl
  · rw [if_neg h0, if_neg h0]
    by_cases hkt : ((kn : ℚ) / kd ≤ t)
    · rw [if_pos ((hk t).1 hkt), if_pos hkt, exec_wp4]; rfl
    · rw [if_neg (fun h => hkt ((hk t).2 h)), if_neg hkt, exec_wp4]; rfl

/-! ### Law of a walk step -/

theorem merge_comp_map {a b c : ℕ} {f : Fin b → Fin c} {g : Fin a → Fin b} (hf : Function.Injective f)
    (hg : Function.Injective g) (τ : Fin c → ℕ) (σ : Fin a → ℕ) :
    merge (f ∘ g) τ σ = merge f τ (merge g (τ ∘ f) σ) := by
  funext j
  by_cases h : ∃ t, f t = j
  · obtain ⟨t, rfl⟩ := h
    rw [merge_apply hf]
    by_cases h' : ∃ u, g u = t
    · obtain ⟨u, rfl⟩ := h'
      rw [merge_apply hg, show f (g u) = (f ∘ g) u from rfl, merge_apply (hf.comp hg)]
    · push_neg at h'
      rw [merge_apply_of _ _ h', merge_apply_of]
      · rfl
      · intro u e; exact h' u (hf e)
  · push_neg at h
    rw [merge_apply_of _ _ h, merge_apply_of]
    intro u e; exact h (g u) e

variable {ab : ℕ}

theorem merge_hvfG (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) (g' : Fin 11 → ℕ) :
    merge (hv ab ∘ fG) (Fin.append h σ) g' = Fin.append (merge fG h g') σ := by
  rw [merge_comp_map (hv_inj ab) fG_inj, append_comp_hv, merge_hv]

theorem append_comp_hvfG (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) : Fin.append h σ ∘ (hv ab ∘ fG) = h ∘ fG := by
  rw [← Function.comp_assoc, append_comp_hv]

/-- **The law of a walk step.** -/
theorem walkStep_law (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool)
    (hbase : ∀ b, ∀ H : (Fin ab → ℕ) → ℝ≥0∞, ∑' τ, (baseRS.den k b σin).dist τ * H τ =
      ∑' B, base.dist B * H (Function.update σin o B.toNat))
    (Cn Cd kn kd : ℕ) (hkd : 0 < kd) (hCd : 0 < Cd) (hCC : Cd ≤ Cn) (C : ℚ) (hC : (Cn : ℚ) / Cd = C)
    (hcop : Nat.Coprime Cn Cd) (sz i : ℕ) (G : (Fin (22 + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((walkStep baseRS o).den k b₀ (Fin.append (walkH Cn Cd kn kd i 1 0) σin)).dist σ' * G σ' =
      ∑' y, (walkBody base C ((kn : ℚ) / kd) sz i).dist y * G (Fin.append (walkEnc Cn Cd kn kd y) σin) := by
  have hCn : 0 < Cn := lt_of_lt_of_le hCd hCC
  have hq : (((Cn - Cd : ℕ) : ℚ) / Cn) = (C - 1) / C := by
    rw [← hC, Nat.cast_sub hCC]
    field_simp
  rw [walkStep, RS.den, tsum_bind, (RS.den_rename (bvv_inj ab) k 0 baseRS b₀ _).1, append_comp_bvv, hbase]
  rw [walkBody, tsum_work, tsum_bind]
  refine tsum_congr fun B => ?_
  rw [dist_inflate]
  congr 1
  rw [merge_bvv, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_readB o Cn Cd kn kd i σin B ho, RS.den,
    tsum_bind, (RS.den_rename ((hv_inj ab).comp fG_inj) k 0 geomRS b₀ _).1, append_comp_hvfG, hs_comp_fG]
  have hgeom := (geomRS_geometric k (max b₀ (mszOut (hv ab ∘ fG)
    (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin)))
    (Cn - Cd) Cn ((C - 1) / C) hCn (Nat.sub_le _ _) hq (Nat.size Cn + 1)
    (Nat.le_mul_of_pos_right _ (by omega)) (e := 107) le_rfl).1
  rw [tsum_bind, hgeom]
  refine tsum_congr fun g => ?_
  rw [dist_inflate]
  congr 1
  dsimp only
  rw [merge_hvfG, merge_walkG, RS.den, tsum_work, tsum_rpure, LS.exec_rename (hv_inj ab), append_comp_hv,
    exec_walkPost Cn Cd kn kd i B g hkd, merge_hv, tsum_rpure]

end Comp
end
end RM
end RegularSampling
