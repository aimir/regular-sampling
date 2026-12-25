/-
  M5, certified numerics: running an HL program inside a larger LOOP layout.

  The compiled program (`a + b + 5` registers) is embedded into `n` registers by an injective `emb`, on registers
  that are zero before and after. The wrapper `hlWrap`
  1. computes `O = 2^κ` into a scratch register `rT` (`κ` an expression of the ambient registers);
  2. loads the register file of the initial HL state: variable `x` gets `O + input x` (an ambient register or `0`),
     arrays are empty, and `O`, `4O` are stored;
  3. runs the compiled program;
  4. writes the result variable `res` as `res⁺`, `res⁻` into two ambient registers, and clears the embedded
     registers.
  `hlWrap_run` turns a triple for the HL program into a run of the wrapper.
-/
import RegularSampling.Machine.RM.HLTriple

namespace RegularSampling

namespace RM

namespace HL

open FullParams

/-! ### Lists of assignments to embedded registers -/

section Lists

variable {k n : ℕ} (emb : Fin k → Fin n)

/-- `emb i := E i` for `i` in a list. -/
def ldAll (E : Fin k → RM.LE n) : List (Fin k) → LS n
  | [] => .skip
  | i :: l => .seq (.assign (emb i) (E i)) (ldAll E l)

/-- The state after `ldAll`, for values `v`. -/
def updL (v : Fin k → ℕ) : List (Fin k) → (Fin n → ℕ) → Fin n → ℕ
  | [], τ => τ
  | i :: l, τ => updL v l (Function.update τ (emb i) (v i))

variable {emb}

/-- Agreement outside the embedded registers. -/
def Out (emb : Fin k → Fin n) (τ τ' : Fin n → ℕ) : Prop := ∀ r, (∀ j, emb j ≠ r) → τ' r = τ r

theorem Out.update {τ τ' : Fin n → ℕ} (h : Out emb τ τ') (j : Fin k) (x : ℕ) :
    Out emb τ (Function.update τ' (emb j) x) := fun r hr => by
  rw [Function.update_of_ne (Ne.symm (hr j))]; exact h r hr

theorem updL_out (v : Fin k → ℕ) {r : Fin n} (hr : ∀ j, emb j ≠ r) :
    ∀ (l : List (Fin k)) (τ : Fin n → ℕ), updL emb v l τ r = τ r
  | [], _ => rfl
  | i :: l, τ => by rw [updL, updL_out v hr l, Function.update_of_ne (Ne.symm (hr i))]

theorem updL_emb (hemb : Function.Injective emb) (v : Fin k → ℕ) :
    ∀ (l : List (Fin k)) (τ : Fin n → ℕ) (j : Fin k), (j ∈ l ∨ τ (emb j) = v j) → updL emb v l τ (emb j) = v j
  | [], _, _, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | i :: l, τ, j, h => by
    rw [updL]
    refine updL_emb hemb v l _ j ?_
    by_cases hij : j = i
    · subst hij; right; simp
    · rcases h with h | h
      · left; simpa [hij] using h
      · right; rw [Function.update_of_ne (fun e => hij (hemb e))]; exact h

theorem updL_finRange (hemb : Function.Injective emb) (v : Fin k → ℕ) (τ : Fin n → ℕ) :
    updL emb v (List.finRange k) τ = merge emb τ v := by
  funext r
  by_cases h : ∃ j, emb j = r
  · obtain ⟨j, rfl⟩ := h
    rw [merge_apply hemb, updL_emb hemb v _ τ j (Or.inl (List.mem_finRange j))]
  · have h' : ∀ j, emb j ≠ r := fun j hj => h ⟨j, hj⟩
    rw [updL_out v h', merge_apply_of _ _ h']

theorem Out.updL {τ τ' : Fin n → ℕ} (h : Out emb τ τ') (v : Fin k → ℕ) :
    ∀ l : List (Fin k), Out emb τ (updL emb v l τ')
  | l => fun r hr => by rw [updL_out v hr]; exact h r hr

theorem ldAll_exec (E : Fin k → RM.LE n) (v : Fin k → ℕ) (τ : Fin n → ℕ)
    (hE : ∀ i τ', Out emb τ τ' → (E i).eval τ' = v i) :
    ∀ (l : List (Fin k)) (τ' : Fin n → ℕ), Out emb τ τ' → (ldAll emb E l).exec τ' = updL emb v l τ'
  | [], _, _ => rfl
  | i :: l, τ', h => by
    show (ldAll emb E l).exec (Function.update τ' (emb i) ((E i).eval τ')) = _
    rw [hE i τ' h, ldAll_exec E v τ hE l _ (h.update i _)]
    rfl

theorem ldAll_steps (E : Fin k → RM.LE n) {c : ℕ} (hc : ∀ i, (E i).steps + 2 ≤ c) :
    ∀ (l : List (Fin k)) (τ : Fin n → ℕ), (ldAll emb E l).steps τ ≤ c * l.length + 1
  | [], _ => by simp [ldAll, LS.steps]
  | i :: l, τ => by
    have := ldAll_steps E hc l (Function.update τ (emb i) ((E i).eval τ))
    have h2 := hc i
    simp only [ldAll, LS.steps, LS.exec, List.length_cons] at this ⊢
    rw [Nat.mul_succ]
    omega

theorem msz_updL (v : Fin k → ℕ) {W : ℕ} (hv : ∀ i, Nat.size (v i) ≤ W) :
    ∀ (l : List (Fin k)) (τ : Fin n → ℕ), msz τ ≤ W → msz (updL emb v l τ) ≤ W
  | [], _, h => h
  | i :: l, τ, h => msz_updL v hv l _ ((msz_update_le τ (emb i) (v i)).trans (max_le h (hv i)))

theorem ldAll_reach (E : Fin k → RM.LE n) (v : Fin k → ℕ) (τ : Fin n → ℕ)
    (hE : ∀ i τ', Out emb τ τ' → (E i).eval τ' = v i) {W : ℕ} (hv : ∀ i, Nat.size (v i) ≤ W) :
    ∀ (l : List (Fin k)) (τ' : Fin n → ℕ), Out emb τ τ' → msz τ' ≤ W → (ldAll emb E l).Reach W τ'
  | [], _, _, _ => trivial
  | i :: l, τ', h, hW => by
    refine ⟨hW, ?_⟩
    show (ldAll emb E l).Reach W (Function.update τ' (emb i) ((E i).eval τ'))
    rw [hE i τ' h]
    exact ldAll_reach E v τ hE hv l _ (h.update i _)
      ((msz_update_le τ' (emb i) (v i)).trans (max_le hW (hv i)))

theorem ldAll_run (E : Fin k → RM.LE n) (v : Fin k → ℕ) (τ : Fin n → ℕ)
    (hE : ∀ i τ', Out emb τ τ' → (E i).eval τ' = v i) {c W : ℕ} (hc : ∀ i, (E i).steps + 2 ≤ c)
    (hv : ∀ i, Nat.size (v i) ≤ W) (hW : msz τ ≤ W) (l : List (Fin k)) :
    LS.Run (ldAll emb E l) τ (updL emb v l τ) (c * l.length + 1) W :=
  ⟨ldAll_exec E v τ hE l τ (fun _ _ => rfl), ldAll_steps E hc l τ,
    ldAll_reach E v τ hE hv l τ (fun _ _ => rfl) hW⟩

end Lists

/-! ### The wrapper -/

section Wrap

variable {a b n : ℕ}

/-- The source of an input variable: an ambient register, or `0`. -/
def srcE (inp : Fin a → Option (Fin n)) (x : Fin a) : RM.LE n :=
  match inp x with
  | none => ec 0
  | some r => ev r

/-- The value of an input variable. -/
def srcV (inp : Fin a → Option (Fin n)) (τ : Fin n → ℕ) (x : Fin a) : ℕ :=
  match inp x with
  | none => 0
  | some r => τ r

theorem srcE_eval (inp : Fin a → Option (Fin n)) (τ : Fin n → ℕ) (x : Fin a) :
    (srcE inp x).eval τ = srcV inp τ x := by
  unfold srcE srcV; cases inp x <;> rfl

theorem srcE_steps (inp : Fin a → Option (Fin n)) (x : Fin a) : (srcE inp x).steps = 1 := by
  unfold srcE; cases inp x <;> rfl

/-- The loading expressions: `O + input` for variables, `O`, `4O`, and `0` elsewhere. -/
def ldE (inp : Fin a → Option (Fin n)) (rT : Fin n) (i : Fin (a + b + 5)) : RM.LE n :=
  if h : i.val < a then eadd (ev rT) (srcE inp ⟨i, h⟩)
  else if i.val = a + b then ev rT else if i.val = a + b + 1 then emul (ev rT) (ec 4) else ec 0

/-- The initial HL state: inputs in the variables, empty arrays. -/
def initSt (inp : Fin a → Option (Fin n)) (τ : Fin n → ℕ) : St a b :=
  ⟨fun x => (srcV inp τ x : ℤ), fun _ _ => 0⟩

theorem ldE_eval (inp : Fin a → Option (Fin n)) (rT : Fin n) (L : ℕ) (τ : Fin n → ℕ) (i : Fin (a + b + 5)) :
    (ldE inp rT i).eval τ = enc (τ rT) L (initSt (b := b) inp τ) i := by
  unfold ldE enc initSt
  by_cases h : i.val < a
  · simp only [dif_pos h, eadd_eval, ev_eval, srcE_eval, encZ]
    omega
  · simp only [dif_neg h]
    by_cases h' : i.val < a + b
    · have h1 : i.val ≠ a + b := by omega
      have h2 : i.val ≠ a + b + 1 := by omega
      simp only [if_neg h1, if_neg h2, dif_pos h', ec_eval, encA, zz]
      simp [arr]
    · simp only [dif_neg h']
      by_cases h1 : i.val = a + b
      · simp [h1]
      · by_cases h2 : i.val = a + b + 1
        · simp [h1, h2, mul_comm]
        · simp [h1, h2]

theorem ldE_steps (inp : Fin a → Option (Fin n)) (rT : Fin n) (i : Fin (a + b + 5)) :
    (ldE (b := b) inp rT i).steps + 2 ≤ 6 := by
  unfold ldE
  split_ifs <;> simp [eadd, emul, ev, ec, RM.LE.steps, srcE_steps]

/-- **The wrapper.** -/
def hlWrap (emb : Fin (a + b + 5) → Fin n) (inp : Fin a → Option (Fin n)) (rT : Fin n) (K : RM.LE n)
    (P : HS a b) (res : Fin a) (op on : Fin n) : LS n :=
  .seq (.assign rT (ec 1)) (.seq (.rep K (.assign rT (eadd (ev rT) (ev rT))))
    (.seq (ldAll emb (ldE inp rT) (List.finRange _)) (.seq (.assign rT (ec 0))
      (.seq ((compile P).rename emb) (.seq (.assign op (esub (ev (emb (rs res))) (ev (emb rO))))
        (.seq (.assign on (esub (ev (emb rO)) (ev (emb (rs res))))) (ldAll emb (fun _ => ec 0) (List.finRange _))))))))

theorem iter_dbl (rT : Fin n) (τ : Fin n → ℕ) (j : ℕ) :
    ((LS.assign rT (eadd (ev rT) (ev rT))).exec)^[j] (Function.update τ rT 1) = Function.update τ rT (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [LS.exec, pow_succ, mul_two]

/-- **Runs of the wrapper.** -/
theorem hlWrap_run {O L : ℕ} (emb : Fin (a + b + 5) → Fin n) (hemb : Function.Injective emb)
    (inp : Fin a → Option (Fin n)) (rT : Fin n) (K : RM.LE n) (P : HS a b) (res : Fin a) (op on : Fin n)
    (hT : ∀ i, emb i ≠ rT) (hop : ∀ i, emb i ≠ op) (hon : ∀ i, emb i ≠ on) (hTo : rT ≠ op) (hTn : rT ≠ on)
    (hon' : op ≠ on) (hinp : ∀ x r, inp x = some r → (∀ i, emb i ≠ r) ∧ r ≠ rT)
    (τ : Fin n → ℕ) (hz : ∀ i, τ (emb i) = 0) (hτT : τ rT = 0) {κ : ℕ}
    (hK : K.eval (Function.update τ rT 1) = κ) (hO : O = 2 ^ κ)
    {Pre Post : St a b → Prop} {S : ℕ} (h : HT O L Pre P Post S) (hg : Good O L (initSt (b := b) inp τ))
    (hpre : Pre (initSt inp τ)) :
    LS.Run (hlWrap emb inp rT K P res op on) τ
      (Function.update (Function.update τ op ((P.exec (initSt inp τ)).s res).toNat) on
        (-(P.exec (initSt inp τ)).s res).toNat)
      (K.steps + 12 * κ + S + 9 * (a + b + 5) + 40) (max (msz τ) (Nat.size (VB O L))) ∧
      Post (P.exec (initSt inp τ)) := by
  have hO1 : 1 ≤ O := by rw [hO]; exact Nat.one_le_two_pow
  set W := max (msz τ) (Nat.size (VB O L)) with hWdef
  set σ0 : St a b := initSt inp τ
  obtain ⟨hrun, hg1, hpost⟩ := h.run hO1 hg hpre
  set σ1 := P.exec σ0
  set z := σ1.s res
  refine ⟨?_, hpost⟩
  have hVB : ∀ v, v ≤ VB O L → Nat.size v ≤ W := fun v hv =>
    (Nat.size_le_size hv).trans (le_max_right _ _)
  have hOVB : O ≤ VB O L := (le_VB_of_lt4 (L := L) hO1 (by omega : O < 4 * O))
  -- 1. `rT := 1`
  have r1 := LS.Run.assign (W := W) rT (ec 1) (le_max_left _ _)
  simp only [ec_eval] at r1
  have hτ1 : msz (Function.update τ rT 1) ≤ W :=
    (msz_update_le τ rT 1).trans (max_le (le_max_left _ _) (hVB 1 (hO1.trans hOVB)))
  -- 2. `rT := 2^κ`
  have r2 := LS.Run.rep (n := K) (s := LS.assign rT (eadd (ev rT) (ev rT))) (S := 6) (W := W)
    (fun j => Function.update τ rT (2 ^ j)) (by simp) hK (fun j hj => by
      have hm : msz (Function.update τ rT (2 ^ j)) ≤ W :=
        (msz_update_le τ rT _).trans (max_le (le_max_left _ _) (hVB _ ((Nat.pow_le_pow_right (by omega) hj.le).trans
          (hO ▸ hOVB))))
      have := LS.Run.assign (W := W) rT (eadd (ev rT) (ev rT)) hm
      refine (this.congr_out ?_).mono (by simp [eadd, ev, RM.LE.steps]) le_rfl
      funext r
      by_cases hr : r = rT
      · subst hr; simp [pow_succ, mul_two]
      · simp [Function.update_of_ne hr]) hτ1
  set τ2 := Function.update τ rT (2 ^ κ) with hτ2def
  have hτ2T : τ2 rT = O := by simp [τ2, hO]
  have hτ2 : msz τ2 ≤ W :=
    (msz_update_le τ rT _).trans (max_le (le_max_left _ _) (hVB _ (hO ▸ hOVB)))
  -- 3. loading the register file
  have hsrc : ∀ τ', Out emb τ2 τ' → initSt (b := b) inp τ' = σ0 := by
    intro τ' hτ'
    show initSt inp τ' = initSt inp τ
    unfold initSt
    congr 1
    funext x
    unfold srcV
    rcases hx : inp x with _ | r
    · rfl
    · obtain ⟨hr1, hr2⟩ := hinp x r hx
      simp only
      rw [hτ' r hr1, hτ2def, Function.update_of_ne hr2]
  have hE : ∀ i τ', Out emb τ2 τ' → (ldE inp rT i).eval τ' = enc O L σ0 i := by
    intro i τ' hτ'
    rw [ldE_eval inp rT L τ' i, hsrc τ' hτ', hτ' rT hT, hτ2T]
  have r3 := ldAll_run (emb := emb) (ldE inp rT) (enc O L σ0) τ2 hE (c := 6) (fun i => ldE_steps inp rT i)
    (fun i => hVB _ (enc_le_VB hO1 hg i)) hτ2 (List.finRange _)
  rw [updL_finRange hemb, List.length_finRange] at r3
  set τ3 := merge emb τ2 (enc O L σ0) with hτ3def
  have hmsz : ∀ (τ' : Fin n → ℕ) (ρ : Fin (a + b + 5) → ℕ), msz τ' ≤ W → msz ρ ≤ Nat.size (VB O L) →
      msz (merge emb τ' ρ) ≤ W := fun τ' ρ h1 h2 =>
    (msz_le_out hemb _).trans (max_le (by rw [merge_comp hemb]; exact h2.trans (le_max_right _ _))
      (by rw [mszOut_merge]; exact (mszOut_le_msz τ').trans h1))
  have hτ3 : msz τ3 ≤ W := hmsz τ2 _ hτ2 (msz_enc hO1 hg)
  -- 4. `rT := 0`
  have r4 := LS.Run.assign (W := W) rT (ec 0) hτ3
  simp only [ec_eval] at r4
  have e4 : Function.update τ3 rT 0 = merge emb τ (enc O L σ0) := by
    funext r
    by_cases hr : ∃ i, emb i = r
    · obtain ⟨i, rfl⟩ := hr
      rw [Function.update_of_ne (hT i), hτ3def, merge_apply hemb, merge_apply hemb]
    · have hr' : ∀ i, emb i ≠ r := fun i hi => hr ⟨i, hi⟩
      rw [merge_apply_of _ _ hr']
      by_cases hrT : r = rT
      · subst hrT; rw [Function.update_self, hτT]
      · rw [Function.update_of_ne hrT, hτ3def, merge_apply_of _ _ hr', hτ2def, Function.update_of_ne hrT]
  rw [e4] at r4
  set τ4 := merge emb τ (enc O L σ0)
  -- 5. the compiled program
  have r5 := LS.Run.rename hemb (τ := τ4) (s := compile P) (σ' := enc O L σ1) (S := S) (W := W) (by rw [merge_comp hemb]; exact hrun.mono le_rfl (le_max_right _ _))
    (by rw [mszOut_merge]; exact (mszOut_le_msz τ).trans (le_max_left _ _))
  rw [merge_merge] at r5
  set τ5 := merge emb τ (enc O L σ1) with hτ5def
  have hτ5 : msz τ5 ≤ W := hmsz τ _ (le_max_left _ _) (msz_enc hO1 hg1)
  have hzO : |z| < O := hg1.1 res
  have g5r : τ5 (emb (rs res)) = encZ O z := by rw [hτ5def, merge_apply hemb, enc_rs]
  have g5O : τ5 (emb rO) = O := by rw [hτ5def, merge_apply hemb, enc_rO]
  -- 6. `res⁺`
  have r6 := LS.Run.assign (W := W) op (esub (ev (emb (rs res))) (ev (emb rO))) hτ5
  have v6 : (esub (ev (emb (rs res))) (ev (emb rO))).eval τ5 = z.toNat := by
    simp only [esub_eval, ev_eval, g5r, g5O, encZ]
    have := abs_lt.1 hzO
    omega
  rw [v6] at r6
  set τ6 := Function.update τ5 op z.toNat
  have hzV : z.toNat ≤ VB O L := le_trans (by have := abs_lt.1 hzO; omega) hOVB
  have hzV' : (-z).toNat ≤ VB O L := le_trans (by have := abs_lt.1 hzO; omega) hOVB
  have hτ6 : msz τ6 ≤ W := (msz_update_le τ5 op _).trans (max_le hτ5 (hVB _ hzV))
  -- 7. `res⁻`
  have r7 := LS.Run.assign (W := W) on (esub (ev (emb rO)) (ev (emb (rs res)))) hτ6
  have v7 : (esub (ev (emb rO)) (ev (emb (rs res)))).eval τ6 = (-z).toNat := by
    simp only [esub_eval, ev_eval, τ6, Function.update_of_ne (hop _), g5r, g5O, encZ]
    have := abs_lt.1 hzO
    omega
  rw [v7] at r7
  set τ7 := Function.update τ6 on (-z).toNat
  have hτ7 : msz τ7 ≤ W := (msz_update_le τ6 on _).trans (max_le hτ6 (hVB _ hzV'))
  -- 8. clearing
  have r8 := ldAll_run (emb := emb) (fun _ => ec 0) (fun _ => 0) τ7 (fun _ _ _ => rfl) (c := 3)
    (fun _ => by simp [ec, RM.LE.steps]) (fun _ => by simp) hτ7 (List.finRange _)
  rw [updL_finRange hemb, List.length_finRange] at r8
  have e8 : merge emb τ7 (fun _ => 0) = Function.update (Function.update τ op z.toNat) on (-z).toNat := by
    funext r
    by_cases hr : ∃ i, emb i = r
    · obtain ⟨i, rfl⟩ := hr
      rw [merge_apply hemb, Function.update_of_ne (hon i), Function.update_of_ne (hop i), hz]
    · have hr' : ∀ i, emb i ≠ r := fun i hi => hr ⟨i, hi⟩
      rw [merge_apply_of _ _ hr']
      simp only [τ7, τ6]
      by_cases hrn : r = on
      · subst hrn; simp
      · rw [Function.update_of_ne hrn, Function.update_of_ne hrn]
        by_cases hro : r = op
        · subst hro; simp
        · rw [Function.update_of_ne hro, Function.update_of_ne hro, hτ5def, merge_apply_of _ _ hr']
  rw [e8] at r8
  refine (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8))))))).mono ?_ le_rfl
  simp only [ec, esub, ev, RM.LE.steps]
  omega

end Wrap

end HL

end RM

end RegularSampling
