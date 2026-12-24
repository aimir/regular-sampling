/-
  [IM] layer L4 (Theorem `cums`): the decomposition of a pairing by the vertex component of a fixed vertex `a`.
  Half-edges `A` carry vertex labels `vl`; a pairing of the half-edges of `U` is *connected* if no nonempty proper
  vertex set `W ⊆ U` is closed under it. Every pairing of `U` splits uniquely into a connected pairing of the
  component `T ∋ a` and a pairing of `U ∖ T`, so `W(U) = Σ_{T ∋ a} W_conn(T) W(U ∖ T)`.
-/
import RegularSampling.Analysis.IMProof.Pairings

namespace RegularSampling.IM

namespace CumAux

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] [Fintype V] [DecidableEq V]

/-- The half-edges of the vertices in `U`. -/
def hz (A : Finset H) (vl : H → V) (U : Finset V) : Finset H := A.filter fun x => vl x ∈ U

/-- `W` is closed under `σ`: the partner of every half-edge of `W` is a half-edge of `W`. -/
def Closed (A : Finset H) (vl : H → V) (σ : Equiv.Perm H) (W : Finset V) : Prop := ∀ x ∈ hz A vl W, vl (σ x) ∈ W

instance (A : Finset H) (vl : H → V) (σ : Equiv.Perm H) (W : Finset V) : Decidable (Closed A vl σ W) := by
  unfold Closed; infer_instance

/-- `σ` connects `U`: no nonempty proper subset of `U` is closed. -/
def Conn (A : Finset H) (vl : H → V) (U : Finset V) (σ : Equiv.Perm H) : Prop :=
  ∀ W ⊆ U, W.Nonempty → Closed A vl σ W → W = U

instance (A : Finset H) (vl : H → V) (U : Finset V) : DecidablePred (Conn A vl U) := fun σ => by
  unfold Conn; infer_instance

/-- The connected pairings of the half-edges of `U`. -/
def connPairs (A : Finset H) (vl : H → V) (U : Finset V) : Finset (Equiv.Perm H) :=
  (pairings (hz A vl U)).filter (Conn A vl U)

/-- The connected Wick sum. -/
def ConnW (c : H → H → ℂ) (A : Finset H) (vl : H → V) (U : Finset V) : ℂ := ∑ σ ∈ connPairs A vl U, pw c σ

variable {A : Finset H} {vl : H → V}

omit [LinearOrder H] [Fintype V] in
theorem mem_hz {U : Finset V} {x : H} : x ∈ hz A vl U ↔ x ∈ A ∧ vl x ∈ U := mem_filter

omit [LinearOrder H] [Fintype V] in
theorem closed_of_pairing {U : Finset V} {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) : Closed A vl σ U :=
  fun x hx => (mem_hz.1 ((h.mem_iff x).2 hx)).2

omit [LinearOrder H] [Fintype V] in
/-- A closed set `T ⊆ U` of a pairing of `U` is invariant: `vl (σ x) ∈ T ↔ vl x ∈ T` for every `x`. -/
theorem closed_iff {U T : Finset V} {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) (hT : Closed A vl σ T)
    (x : H) : vl (σ x) ∈ T ↔ vl x ∈ T := by
  by_cases hx : x ∈ hz A vl U
  · constructor
    · intro h1
      have h2 : σ x ∈ hz A vl T := mem_hz.2 ⟨(mem_hz.1 ((h.mem_iff x).2 hx)).1, h1⟩
      have := hT (σ x) h2
      rwa [h.1 x] at this
    · intro h1; exact hT x (mem_hz.2 ⟨(mem_hz.1 hx).1, h1⟩)
  · rw [(h.2 x).2 hx]

omit [LinearOrder H] [Fintype V] in
theorem closed_sdiff {U T : Finset V} {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) (hT : Closed A vl σ T) :
    Closed A vl σ (U \ T) := by
  intro x hx
  obtain ⟨hxA, hxU⟩ := mem_hz.1 hx
  rw [mem_sdiff] at hxU ⊢
  exact ⟨closed_of_pairing h x (mem_hz.2 ⟨hxA, hxU.1⟩), fun h' => hxU.2 ((closed_iff h hT x).1 h')⟩

/-! ### Restriction of a pairing to an invariant vertex set -/

open Classical in
/-- `σ` on the half-edges of `T`, the identity elsewhere (when `T` is invariant). -/
noncomputable def restr (vl : H → V) (σ : Equiv.Perm H) (T : Finset V) : Equiv.Perm H :=
  if h : ∀ x, vl (σ x) ∈ T ↔ vl x ∈ T then
    { toFun := fun x => if vl x ∈ T then σ x else x
      invFun := fun x => if vl x ∈ T then σ⁻¹ x else x
      left_inv := fun x => by
        by_cases hx : vl x ∈ T
        · simp [hx, (h x).2 hx]
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : vl x ∈ T
        · have : vl (σ.symm x) ∈ T := by
            have := h (σ.symm x); rw [Equiv.apply_symm_apply] at this; exact this.1 hx
          simp [Equiv.Perm.inv_def, hx, this]
        · simp [hx] }
  else 1

omit [LinearOrder H] [Fintype V] in
theorem restr_apply {σ : Equiv.Perm H} {T : Finset V} (h : ∀ x, vl (σ x) ∈ T ↔ vl x ∈ T) (x : H) :
    restr vl σ T x = if vl x ∈ T then σ x else x := by
  classical
  rw [restr, dif_pos h]
  rfl

omit [LinearOrder H] [Fintype V] in
/-- The restriction of a pairing of `U` to an invariant `T ⊆ U` is a pairing of `T`. -/
theorem restr_pairing {U T : Finset V} {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) (hTU : T ⊆ U)
    (hT : Closed A vl σ T) : IsPairing (hz A vl T) (restr vl σ T) := by
  have hiff := closed_iff h hT
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [restr_apply hiff, restr_apply hiff]
    by_cases hx : vl x ∈ T
    · rw [if_pos hx, if_pos ((hiff x).2 hx), h.1 x]
    · rw [if_neg hx, if_neg hx]
  · rw [restr_apply hiff, mem_hz]
    by_cases hx : vl x ∈ T
    · rw [if_pos hx, h.2 x, mem_hz]
      simp [hx, hTU hx]
    · simp [hx]

omit [LinearOrder H] [Fintype V] in
theorem restr_mul {U T : Finset V} {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) (hT : Closed A vl σ T) :
    σ = restr vl σ T * restr vl σ (U \ T) := by
  have hiff := closed_iff h hT
  have hiff' := closed_iff h (closed_sdiff h hT)
  ext x
  rw [Equiv.Perm.mul_apply, restr_apply hiff', restr_apply hiff]
  by_cases hx : vl x ∈ T
  · have : vl x ∉ U \ T := fun h' => (mem_sdiff.1 h').2 hx
    rw [if_neg this, if_pos hx]
  by_cases hxU : vl x ∈ U
  · have hd : vl x ∈ U \ T := mem_sdiff.2 ⟨hxU, hx⟩
    rw [if_pos hd, if_neg (fun h' => hx ((hiff x).1 h'))]
  · have hfix : σ x = x := (h.2 x).2 (fun h' => hxU (mem_hz.1 h').2)
    have : vl x ∉ U \ T := fun h' => hxU (mem_sdiff.1 h').1
    rw [if_neg this, if_neg hx, hfix]

omit [Fintype V] in
theorem pw_restr (c : H → H → ℂ) {U T : Finset V} {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ)
    (hT : Closed A vl σ T) : pw c σ = pw c (restr vl σ T) * pw c (restr vl σ (U \ T)) := by
  have hiff := closed_iff h hT
  have hiff' := closed_iff h (closed_sdiff h hT)
  have hsplit : univ.filter (fun x => x < σ x) =
      univ.filter (fun x => x < restr vl σ T x) ∪ univ.filter (fun x => x < restr vl σ (U \ T) x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, restr_apply hiff, restr_apply hiff']
    by_cases hx : vl x ∈ T
    · have : vl x ∉ U \ T := fun h' => (mem_sdiff.1 h').2 hx
      simp [hx, this]
    by_cases hxU : vl x ∈ U
    · have hd : vl x ∈ U \ T := mem_sdiff.2 ⟨hxU, hx⟩
      simp [hx, hd]
    · have hfix : σ x = x := (h.2 x).2 (fun h' => hxU (mem_hz.1 h').2)
      have : vl x ∉ U \ T := fun h' => hxU (mem_sdiff.1 h').1
      simp [hx, this, hfix]
  have hdisj : Disjoint (univ.filter (fun x => x < restr vl σ T x))
      (univ.filter (fun x => x < restr vl σ (U \ T) x)) := by
    rw [disjoint_filter]
    intro x _ h1 h2
    rw [restr_apply hiff] at h1
    rw [restr_apply hiff'] at h2
    by_cases hx : vl x ∈ T
    · have : vl x ∉ U \ T := fun h' => (mem_sdiff.1 h').2 hx
      rw [if_neg this] at h2; exact lt_irrefl _ h2
    · rw [if_neg hx] at h1; exact lt_irrefl _ h1
  rw [pw, hsplit, prod_union hdisj, pw, pw]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    have h1 := (mem_filter.1 hx).2
    rw [restr_apply hiff] at h1 ⊢
    by_cases hxT : vl x ∈ T
    · rw [if_pos hxT]
    · rw [if_neg hxT] at h1; exact absurd h1 (lt_irrefl _)
  · refine prod_congr rfl fun x hx => ?_
    have h1 := (mem_filter.1 hx).2
    rw [restr_apply hiff'] at h1 ⊢
    by_cases hxT : vl x ∈ U \ T
    · rw [if_pos hxT]
    · rw [if_neg hxT] at h1; exact absurd h1 (lt_irrefl _)

/-! ### The component of `a` -/

/-- The least closed subset of `U` containing `a`. -/
def comp (A : Finset H) (vl : H → V) (U : Finset V) (a : V) (σ : Equiv.Perm H) : Finset V :=
  U.filter fun v => ∀ W ∈ U.powerset, a ∈ W → Closed A vl σ W → v ∈ W

omit [LinearOrder H] in
theorem comp_sub {U : Finset V} {a : V} {σ : Equiv.Perm H} : comp A vl U a σ ⊆ U := filter_subset _ _

omit [LinearOrder H] in
theorem mem_comp_self {U : Finset V} {a : V} (ha : a ∈ U) {σ : Equiv.Perm H} : a ∈ comp A vl U a σ :=
  mem_filter.2 ⟨ha, fun _ _ h _ => h⟩

omit [LinearOrder H] in
theorem comp_min {U W : Finset V} {a : V} {σ : Equiv.Perm H} (hW : W ⊆ U) (haW : a ∈ W)
    (hc : Closed A vl σ W) : comp A vl U a σ ⊆ W :=
  fun v hv => (mem_filter.1 hv).2 W (mem_powerset.2 hW) haW hc

omit [LinearOrder H] in
theorem comp_closed {U : Finset V} {a : V} (ha : a ∈ U) {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) :
    Closed A vl σ (comp A vl U a σ) := by
  intro x hx
  obtain ⟨hxA, hxc⟩ := mem_hz.1 hx
  obtain ⟨hxU, hall⟩ := mem_filter.1 hxc
  refine mem_filter.2 ⟨closed_of_pairing h x (mem_hz.2 ⟨hxA, hxU⟩), fun W hW haW hcW => ?_⟩
  exact hcW x (mem_hz.2 ⟨hxA, hall W hW haW hcW⟩)

omit [LinearOrder H] in
/-- The restriction of a pairing to the component of `a` is connected. -/
theorem restr_comp_conn {U : Finset V} {a : V} (ha : a ∈ U) {σ : Equiv.Perm H} (h : IsPairing (hz A vl U) σ) :
    Conn A vl (comp A vl U a σ) (restr vl σ (comp A vl U a σ)) := by
  set T := comp A vl U a σ with hTdef
  have hT := comp_closed ha h
  have hiff := closed_iff h hT
  intro W hWT hWne hWc
  -- `W` is closed under `σ`
  have hWσ : Closed A vl σ W := fun x hx => by
    have := hWc x hx
    rwa [restr_apply hiff, if_pos (hWT (mem_hz.1 hx).2)] at this
  by_cases haW : a ∈ W
  · exact Subset.antisymm hWT (comp_min (hWT.trans comp_sub) haW hWσ)
  · exfalso
    have hiffW := closed_iff h hWσ
    have hc : Closed A vl σ (T \ W) := fun x hx => by
      obtain ⟨hxA, hxTW⟩ := mem_hz.1 hx
      obtain ⟨hxT, hxW⟩ := mem_sdiff.1 hxTW
      exact mem_sdiff.2 ⟨hT x (mem_hz.2 ⟨hxA, hxT⟩), fun h' => hxW ((hiffW x).1 h')⟩
    have hsub := comp_min (σ := σ) (A := A) (vl := vl) ((sdiff_subset).trans comp_sub)
      (mem_sdiff.2 ⟨mem_comp_self ha, haW⟩) hc
    obtain ⟨w, hw⟩ := hWne
    have := hsub (hWT hw)
    exact (mem_sdiff.1 this).2 hw

/-! ### Gluing -/

omit [LinearOrder H] in
theorem glue_apply {U T : Finset V} (hTU : T ⊆ U) {σ₁ σ₂ : Equiv.Perm H} (h₁ : IsPairing (hz A vl T) σ₁)
    (h₂ : IsPairing (hz A vl (U \ T)) σ₂) (x : H) :
    (σ₁ * σ₂) x = if vl x ∈ T then σ₁ x else σ₂ x := by
  rw [Equiv.Perm.mul_apply]
  by_cases hx : vl x ∈ T
  · rw [if_pos hx, (h₂.2 x).2 (fun h' => (mem_sdiff.1 (mem_hz.1 h').2).2 hx)]
  · rw [if_neg hx]
    by_cases hx2 : x ∈ hz A vl (U \ T)
    · have hy := (h₂.mem_iff x).2 hx2
      exact (h₁.2 _).2 (fun h' => (mem_sdiff.1 (mem_hz.1 hy).2).2 (mem_hz.1 h').2)
    · rw [(h₂.2 x).2 hx2]
      exact (h₁.2 x).2 (fun h' => hx (mem_hz.1 h').2)

omit [LinearOrder H] in
theorem glue_pairing {U T : Finset V} (hTU : T ⊆ U) {σ₁ σ₂ : Equiv.Perm H} (h₁ : IsPairing (hz A vl T) σ₁)
    (h₂ : IsPairing (hz A vl (U \ T)) σ₂) : IsPairing (hz A vl U) (σ₁ * σ₂) := by
  have hg := glue_apply hTU h₁ h₂
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hg x]
    by_cases hx : vl x ∈ T
    · rw [if_pos hx, hg]
      have : vl (σ₁ x) ∈ T := by
        by_cases hxA : x ∈ hz A vl T
        · exact (mem_hz.1 ((h₁.mem_iff x).2 hxA)).2
        · rw [(h₁.2 x).2 hxA]; exact hx
      rw [if_pos this, h₁.1 x]
    · rw [if_neg hx, hg]
      have : vl (σ₂ x) ∉ T := by
        by_cases hxA : x ∈ hz A vl (U \ T)
        · exact (mem_sdiff.1 (mem_hz.1 ((h₂.mem_iff x).2 hxA)).2).2
        · rw [(h₂.2 x).2 hxA]; exact hx
      rw [if_neg this, h₂.1 x]
  · rw [hg x]
    by_cases hx : vl x ∈ T
    · rw [if_pos hx, h₁.2 x, mem_hz, mem_hz]
      simp [hx, hTU hx]
    · rw [if_neg hx, h₂.2 x, mem_hz, mem_hz, mem_sdiff]
      simp [hx]

omit [LinearOrder H] in
theorem glue_closed {U T : Finset V} (hTU : T ⊆ U) {σ₁ σ₂ : Equiv.Perm H} (h₁ : IsPairing (hz A vl T) σ₁)
    (h₂ : IsPairing (hz A vl (U \ T)) σ₂) : Closed A vl (σ₁ * σ₂) T := by
  intro x hx
  rw [glue_apply hTU h₁ h₂, if_pos (mem_hz.1 hx).2]
  exact (mem_hz.1 ((h₁.mem_iff x).2 hx)).2

omit [LinearOrder H] in
theorem glue_comp {U T : Finset V} {a : V} (haT : a ∈ T) (hTU : T ⊆ U) {σ₁ σ₂ : Equiv.Perm H}
    (h₁ : IsPairing (hz A vl T) σ₁) (hc : Conn A vl T σ₁) (h₂ : IsPairing (hz A vl (U \ T)) σ₂) :
    comp A vl U a (σ₁ * σ₂) = T := by
  have hcl := glue_closed hTU h₁ h₂
  have hsub := comp_min (a := a) hTU haT hcl
  refine Subset.antisymm hsub ?_
  have hp := glue_pairing hTU h₁ h₂
  have hcc := comp_closed (hTU haT) hp
  -- the component is closed under `σ₁`
  have hc1 : Closed A vl σ₁ (comp A vl U a (σ₁ * σ₂)) := fun x hx => by
    have := hcc x hx
    rwa [glue_apply hTU h₁ h₂, if_pos (hsub (mem_hz.1 hx).2)] at this
  rw [hc _ hsub ⟨a, mem_comp_self (hTU haT)⟩ hc1]

omit [LinearOrder H] in
theorem restr_glue_left {U T : Finset V} (hTU : T ⊆ U) {σ₁ σ₂ : Equiv.Perm H} (h₁ : IsPairing (hz A vl T) σ₁)
    (h₂ : IsPairing (hz A vl (U \ T)) σ₂) : restr vl (σ₁ * σ₂) T = σ₁ := by
  have hp := glue_pairing hTU h₁ h₂
  have hiff := closed_iff hp (glue_closed hTU h₁ h₂)
  ext x
  rw [restr_apply hiff, glue_apply hTU h₁ h₂]
  by_cases hx : vl x ∈ T
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, (h₁.2 x).2 (fun h' => hx (mem_hz.1 h').2)]

omit [LinearOrder H] in
theorem restr_glue_right {U T : Finset V} (hTU : T ⊆ U) {σ₁ σ₂ : Equiv.Perm H} (h₁ : IsPairing (hz A vl T) σ₁)
    (h₂ : IsPairing (hz A vl (U \ T)) σ₂) : restr vl (σ₁ * σ₂) (U \ T) = σ₂ := by
  have hp := glue_pairing hTU h₁ h₂
  have hiff := closed_iff hp (closed_sdiff hp (glue_closed hTU h₁ h₂))
  ext x
  rw [restr_apply hiff, glue_apply hTU h₁ h₂]
  by_cases hx : vl x ∈ U \ T
  · rw [if_pos hx, if_neg (mem_sdiff.1 hx).2]
  · rw [if_neg hx, (h₂.2 x).2 (fun h' => hx (mem_hz.1 h').2)]

/-- **The component decomposition** ([IM] Theorem `cums`): every pairing of `U` is a connected pairing of the
component `T ∋ a` glued to a pairing of `U ∖ T`. -/
theorem Wsum_decomp (c : H → H → ℂ) {U : Finset V} {a : V} (ha : a ∈ U) :
    Wsum c (hz A vl U) =
      ∑ T ∈ U.powerset.filter (fun T => a ∈ T), ConnW c A vl T * Wsum c (hz A vl (U \ T)) := by
  have hmaps : ∀ σ ∈ pairings (hz A vl U), comp A vl U a σ ∈ U.powerset.filter (fun T => a ∈ T) := fun σ _ =>
    mem_filter.2 ⟨mem_powerset.2 comp_sub, mem_comp_self ha⟩
  rw [Wsum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hTU, haT⟩ : T ⊆ U ∧ a ∈ T := by rw [mem_filter, mem_powerset] at hT; exact hT
  rw [ConnW, Wsum, sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun σ => (restr vl σ T, restr vl σ (U \ T))) (fun p => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hσp, hσT⟩ := mem_filter.1 hσ
    have hp := mem_pairings.1 hσp
    have hcl : Closed A vl σ T := hσT ▸ comp_closed ha hp
    have hconn := restr_comp_conn ha hp
    rw [hσT] at hconn
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_pairings.2 (restr_pairing hp hTU hcl), hconn⟩,
      mem_pairings.2 (restr_pairing hp sdiff_subset (closed_sdiff hp hcl))⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨h1p, h1c⟩ := mem_filter.1 h1
    exact mem_filter.2 ⟨mem_pairings.2 (glue_pairing hTU (mem_pairings.1 h1p) (mem_pairings.1 h2)),
      glue_comp haT hTU (mem_pairings.1 h1p) h1c (mem_pairings.1 h2)⟩
  · intro σ hσ
    obtain ⟨hσp, hσT⟩ := mem_filter.1 hσ
    have hp := mem_pairings.1 hσp
    have hcl : Closed A vl σ T := hσT ▸ comp_closed ha hp
    exact (restr_mul hp hcl).symm
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    have h1p := mem_pairings.1 (mem_filter.1 h1).1
    have h2p := mem_pairings.1 h2
    exact Prod.ext (restr_glue_left hTU h1p h2p) (restr_glue_right hTU h1p h2p)
  · intro σ hσ
    obtain ⟨hσp, hσT⟩ := mem_filter.1 hσ
    have hp := mem_pairings.1 hσp
    have hcl : Closed A vl σ T := hσT ▸ comp_closed ha hp
    exact pw_restr c hp hcl

end CumAux

end RegularSampling.IM
