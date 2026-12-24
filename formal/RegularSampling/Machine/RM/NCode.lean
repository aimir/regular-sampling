/-
  M5, layer LN: programs over `k` natural-number variables. A valuation `ν : Fin k → ℕ` is kept on the VM stack as
  the canonical bit strings of its values, variable 0 on top (`encN`). `NCode k` is the level of abstract programs on
  valuations, lifted from the VM like the VM is lifted from the symbol stacks: three-address operations
  (`ν i := c`, `ν i := ν j`, `ν i := ν j ∘ ν l` for `+ − × / % <`), a fair coin, and the test `ν 0 ≠ 0`.
-/
import RegularSampling.Machine.RM.VMNat2

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Valuations on the stack -/

/-- Valuations of `k` natural-number variables. -/
abbrev Val (k : ℕ) := Fin k → ℕ

/-- The VM stack of a valuation: the canonical bits of each variable, variable 0 on top. -/
def encN {k : ℕ} (ν : Val k) : VS := List.ofFn fun i => Nat.bits (ν i)

/-- Decoding a stack as a valuation. -/
def decN (k : ℕ) (vs : VS) : Val k := fun i => bitsVal (vs.getD i [])

@[simp] theorem length_encN {k : ℕ} (ν : Val k) : (encN ν).length = k := by simp [encN]

theorem getElem_encN {k : ℕ} (ν : Val k) (i : ℕ) (hi : i < (encN ν).length) :
    (encN ν)[i] = Nat.bits (ν ⟨i, by simpa using hi⟩) := by
  simp [encN]

theorem getD_encN {k : ℕ} (ν : Val k) (i : Fin k) : (encN ν).getD i [] = Nat.bits (ν i) := by
  rw [List.getD_eq_getElem _ _ (by simp), getElem_encN]

theorem decN_encN {k : ℕ} (ν : Val k) : decN k (encN ν) = ν := by
  funext i; simp only [decN, getD_encN, bitsVal_bits]

/-- Canonical stacks: the stacks of valuations. -/
def NCanon (k : ℕ) (vs : VS) : Prop := vs = encN (decN k vs)

theorem nCanon_encN {k : ℕ} (ν : Val k) : NCanon k (encN ν) := by rw [NCanon, decN_encN]

theorem encN_update {k : ℕ} (ν : Val k) (i : Fin k) (c : ℕ) :
    encN (Function.update ν i c) = (encN ν).set i (Nat.bits c) := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    rw [getElem_encN, List.getElem_set]
    by_cases h : (i : ℕ) = n
    · subst h; simp
    · rw [if_neg h, getElem_encN]
      have : (⟨n, by simpa using h₁⟩ : Fin k) ≠ i := fun e => h (by rw [← e])
      rw [Function.update_of_ne this]

/-- The size of a valuation: the size of its stack. -/
def nsz {k : ℕ} (ν : Val k) : ℕ := vsize (encN ν)

/-! ### The N level -/

/-- The N-level abstraction. -/
def NAbs (k : ℕ) (cs : List (Col 8)) : Val k := decN k (VAbs cs)

/-- The N-level invariant: a VM state whose stack is canonical. -/
def NInv (k : ℕ) (cs : List (Col 8)) : Prop := VInvC cs ∧ NCanon k (VAbs cs)

/-- Programs on valuations. -/
abbrev NCode (k : ℕ) := ACode (NAbs k) (NInv k)

/-- **An N-level operation** from a VM program acting on canonical stacks as `f`. -/
def nOp {k : ℕ} (P : VCode) (F : VS → VS) (n s : VS → ℕ) (h : Spec P (NCanon k) F n s) (f : Val k → Val k)
    (hf : ∀ ν, F (encN ν) = encN (f ν)) :
    OpImpl (NAbs k) (NInv k) f (fun ν => n (encN ν) * W (s (encN ν))) :=
  ACode.liftOp P (decN k) (NCanon k) F f _
    (fun a ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val k, a = encN ν := ⟨_, ha⟩
      obtain ⟨hpt, hc⟩ := h _ ha
      exact ⟨hpt, by rw [decN_encN]; exact hc⟩)
    (fun a ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val k, a = encN ν := ⟨_, ha⟩
      rw [hf]; exact nCanon_encN _)
    (fun a ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val k, a = encN ν := ⟨_, ha⟩
      rw [hf, decN_encN, decN_encN])

/-- The test `ν 0 ≠ 0`, reading the head of the stack. -/
def nTest (k : ℕ) : TestImpl (NAbs (k + 1)) (NInv (k + 1)) (fun ν => decide (ν 0 ≠ 0))
    (fun ν => U (vsize (encN ν))) :=
  (vmTest kBit).lift (decN (k + 1)) (NCanon (k + 1)) _ _
    (fun a ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val (k + 1), a = encN ν := ⟨_, ha⟩
      rw [decN_encN]
      simp only [encN, List.ofFn_succ]
      by_cases h0 : ν 0 = 0
      · simp [h0, vhead, kBit]
      · obtain ⟨b, l, hb⟩ : ∃ b l, Nat.bits (ν 0) = b :: l := by
          rcases h : Nat.bits (ν 0) with _ | ⟨b, l⟩
          · exact absurd ((bits_eq_nil_iff _).1 h) h0
          · exact ⟨b, l, rfl⟩
        simp [hb, vhead, kBit, h0])
    (fun a ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val (k + 1), a = encN ν := ⟨_, ha⟩
      rw [decN_encN])

/-! ### Picking and storing variables -/

/-- Copy item `j` to the top. -/
def pickL (j : ℕ) : List Ins := [.roll j, .dup, .bury (j + 1)]

/-- Store the top item into position `i` (of the stack below it). -/
def storeL (i : ℕ) : List Ins := [.bury (i + 1), .roll i, .drop]

theorem split_at (L : VS) (j : ℕ) (hj : j < L.length) : L = L.take j ++ L[j] :: L.drop (j + 1) := by
  rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]

theorem runL_pick' (l : VS) (x : List Bool) (t : VS) : runL (pickL l.length) (l ++ x :: t) = x :: (l ++ x :: t) := by
  simp only [pickL, runL_cons, runL_nil, Ins.sem]
  rw [rollV_split, dupV_cons]
  have := buryV_split (x :: l) x t
  simpa using this

theorem runL_pick (L : VS) (j : ℕ) (hj : j < L.length) : runL (pickL j) L = L[j] :: L := by
  have hl : (L.take j).length = j := by simp; omega
  have h := runL_pick' (L.take j) L[j] (L.drop (j + 1))
  rw [hl, ← split_at L j hj] at h
  exact h

theorem set_mid (l : VS) (x y : List Bool) (t : VS) : (l ++ x :: t).set l.length y = l ++ y :: t := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem runL_store' (l : VS) (x y : List Bool) (t : VS) :
    runL (storeL l.length) (y :: (l ++ x :: t)) = l ++ y :: t := by
  simp only [storeL, runL_cons, runL_nil, Ins.sem]
  have e1 := buryV_split (l ++ [x]) y t
  simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at e1
  rw [e1, rollV_split]
  rfl

theorem runL_store (L : VS) (y : List Bool) (i : ℕ) (hi : i < L.length) :
    runL (storeL i) (y :: L) = L.set i y := by
  have hl : (L.take i).length = i := by simp; omega
  have h := runL_store' (L.take i) L[i] y (L.drop (i + 1))
  have h2 := set_mid (L.take i) L[i] y (L.drop (i + 1))
  rw [hl, ← split_at L i hi] at h h2
  rw [h, h2]

/-! ### Uniform cost bounds -/

/-- The uniform cost bound of an N-level operation at size `V`, with constant `A`: `A (V+1)²` steps in space
`A (V+1)`. -/
def nK (A V : ℕ) : ℕ := A * (V + 1) ^ 2 * W (A * (V + 1))

theorem nK_mono {A A' V V' : ℕ} (hA : A ≤ A') (hV : V ≤ V') : nK A V ≤ nK A' V' := by
  unfold nK
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left (by omega) 2))
    (W_mono (Nat.mul_le_mul hA (by omega)))

/-- The constant of N-level operations on `k` variables with constants of bit length at most `c`. -/
def nA (k c : ℕ) : ℕ := (30 * (k + 3) + c + 2) ^ 12

theorem spB_le_pow (is : List Ins) (A : ℕ) (hA1 : 1 ≤ A) (hA : ∀ i ∈ is, i.spc ≤ A ∧ i.grow ≤ A) :
    spB is ≤ A ^ (is.length + 1) := by
  induction is with
  | nil => simpa [spB] using hA1
  | cons i is ih =>
    rw [spB, List.length_cons]
    have h1 := hA i (by simp)
    have h2 := ih (fun j hj => hA j (by simp [hj]))
    refine max_le (h1.1.trans ?_) ((Nat.mul_le_mul h1.2 h2).trans ?_)
    · calc A = A ^ 1 := (pow_one A).symm
        _ ≤ A ^ (is.length + 1 + 1) := Nat.pow_le_pow_right hA1 (by omega)
    · rw [← pow_succ']

theorem vsize_eq_sum (vs : VS) : vsize vs = (vs.map fun x => x.length + 1).sum := by
  induction vs with
  | nil => rfl
  | cons x vs ih => rw [vsize_cons, ih, List.map_cons, List.sum_cons]

theorem len_le_vsize {vs : VS} {x : List Bool} (hx : x ∈ vs) : x.length + 1 ≤ vsize vs := by
  rw [vsize_eq_sum]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)

theorem len_bits_le_nsz {k : ℕ} (ν : Val k) (j : Fin k) : (Nat.bits (ν j)).length + 1 ≤ nsz ν :=
  len_le_vsize (List.mem_ofFn.2 ⟨j, rfl⟩)

theorem runL_append (l₁ l₂ : List Ins) (vs : VS) : runL (l₁ ++ l₂) vs = runL l₂ (runL l₁ vs) := by
  simp [runL, List.foldl_append]

/-- The cost of a straight-line instruction list within the uniform bound. -/
theorem progLin_nK (is : List Ins) (A V : ℕ) (hlen : is.length + 2 ≤ A) (hsp : spB is ≤ A) :
    (is.length + 2) * W (spB is * (V + 1)) ≤ nK A V := by
  unfold nK
  exact Nat.mul_le_mul (hlen.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (W_mono (Nat.mul_le_mul_right _ hsp))

theorem ins_bound_pick {k : ℕ} (j : ℕ) (hj : j < k + 1) :
    ∀ i ∈ pickL j, i.spc ≤ 30 * (k + 3) + 2 ∧ i.grow ≤ 30 * (k + 3) + 2 := by
  intro i hi
  simp only [pickL, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp [Ins.spc, Ins.grow] <;> omega

theorem ins_bound_store {k : ℕ} (i₀ : ℕ) (hi₀ : i₀ < k) :
    ∀ i ∈ storeL i₀, i.spc ≤ 30 * (k + 3) + 2 ∧ i.grow ≤ 30 * (k + 3) + 2 := by
  intro i hi
  simp only [storeL, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp [Ins.spc, Ins.grow] <;> omega

/-! ### Three-address operations -/

section Ops

variable {k : ℕ}

/-- `ν i := c`. -/
def setL (i : Fin k) (c : ℕ) : List Ins := .push (Nat.bits c) :: storeL i

theorem runL_set (ν : Val k) (i : Fin k) (c : ℕ) :
    runL (setL i c) (encN ν) = encN (Function.update ν i c) := by
  simp only [setL, runL_cons, Ins.sem]
  rw [runL_store _ _ _ (by simp), encN_update]

/-- **`ν i := c`** at level N. -/
def nSetI (i : Fin k) (c : ℕ) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i c) (fun ν => nK (nA k (Nat.size c)) (nsz ν)) :=
  (nOp _ _ _ _ (Spec.progLin (setL i c) (NCanon k)) _ (fun ν => runL_set ν i c)).mono fun ν => by
    have hb : ∀ x ∈ setL i c, x.spc ≤ 30 * (k + 3) + Nat.size c + 2 ∧ x.grow ≤ 30 * (k + 3) + Nat.size c + 2 := by
      intro x hx
      simp only [setL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [Ins.spc, Ins.grow, ← Nat.size_eq_bits_len]; omega
      · have := ins_bound_store (k := k) i i.isLt x hx; omega
    have hsp := spB_le_pow _ _ (by omega) hb
    have hl : (setL i c).length = 4 := rfl
    rw [hl] at hsp
    refine progLin_nK _ _ _ ?_ (hsp.trans ?_)
    · rw [hl]; unfold nA
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    · unfold nA; exact Nat.pow_le_pow_right (by omega) (by norm_num)

/-- `ν i := ν j`. -/
def copyL (i j : Fin k) : List Ins := pickL j ++ storeL i

theorem runL_copy (ν : Val k) (i j : Fin k) :
    runL (copyL i j) (encN ν) = encN (Function.update ν i (ν j)) := by
  rw [copyL, runL_append, runL_pick _ _ (by simp), getElem_encN, runL_store _ _ _ (by simp), encN_update]

/-- **`ν i := ν j`** at level N. -/
def nCopyI (i j : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (ν j)) (fun ν => nK (nA k 0) (nsz ν)) :=
  (nOp _ _ _ _ (Spec.progLin (copyL i j) (NCanon k)) _ (fun ν => runL_copy ν i j)).mono fun ν => by
    have hb : ∀ x ∈ copyL i j, x.spc ≤ 30 * (k + 3) + 0 + 2 ∧ x.grow ≤ 30 * (k + 3) + 0 + 2 := by
      intro x hx
      simp only [copyL, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ins_bound_pick (k := k) j (by omega) x hx
      · exact ins_bound_store (k := k) i i.isLt x hx
    have hsp := spB_le_pow _ _ (by omega) hb
    have hl : (copyL i j).length = 6 := rfl
    rw [hl] at hsp
    refine progLin_nK _ _ _ ?_ (hsp.trans ?_)
    · rw [hl]; unfold nA
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    · unfold nA; exact Nat.pow_le_pow_right (by omega) (by norm_num)

/-- Push `ν l`, then `ν j` (on top). -/
def pick2L (j l : Fin k) : List Ins := pickL l ++ pickL (j + 1)

theorem runL_pick2 (ν : Val k) (j l : Fin k) :
    runL (pick2L j l) (encN ν) = Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν := by
  rw [pick2L, runL_append, runL_pick (encN ν) l (by simp), getElem_encN,
    runL_pick (Nat.bits (ν l) :: encN ν) (j + 1) (by simp)]
  simp [getElem_encN]

theorem nA_ge (k : ℕ) : 10 ^ 9 ≤ nA k 0 ∧ (30 * (k + 3) + 2) ^ 7 ≤ nA k 0 := by
  unfold nA
  have hB : 92 ≤ 30 * (k + 3) + 0 + 2 := by omega
  constructor
  · calc 10 ^ 9 ≤ 92 ^ 12 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hB 12
  · calc (30 * (k + 3) + 2) ^ 7 ≤ (30 * (k + 3) + 0 + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- **A binary operation** `ν i := g (ν j) (ν l)` from a VM program computing `g` on the top two items. -/
def nBinI (opP : VCode) (g : ℕ → ℕ → ℕ) {n₀ s₀ : VS → ℕ}
    (hop : Spec opP (fun vs => 2 ≤ vs.length)
      (fun vs => Nat.bits (g (bitsVal (vs.headD [])) (bitsVal (vs.tail.headD []))) :: vs.tail.tail) n₀ s₀)
    (hn : ∀ vs, n₀ vs ≤ 10 ^ 5 * (vsize vs + 1) ^ 2) (hs : ∀ vs, s₀ vs ≤ 10 ^ 8 * (vsize vs + 1))
    (hg : ∀ a b, (Nat.bits (g a b)).length ≤ (Nat.bits a).length + (Nat.bits b).length + 1)
    (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (g (ν j) (ν l))) (fun ν => nK (nA k 0) (nsz ν)) := by
  have h1 := Spec.progLin (pick2L j l) (NCanon k)
  have h2 := Spec.progLin (storeL i) (fun _ => True)
  have h := h1.seq (hop.seq h2 (fun _ _ => trivial)) (fun vs hv => by
    rw [hv, runL_pick2]; simp)
  have hbp : spB (pick2L j l) ≤ (30 * (k + 3) + 2) ^ 7 := by
    have := spB_le_pow (pick2L j l) (30 * (k + 3) + 2) (by omega) (fun x hx => by
      simp only [pick2L, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ins_bound_pick (k := k) l (by omega) x hx
      · exact ins_bound_pick (k := k) (j + 1) (by omega) x hx)
    simpa [pick2L, pickL] using this
  have hbs : spB (storeL i) ≤ (30 * (k + 3) + 2) ^ 4 := by
    have := spB_le_pow (storeL i) (30 * (k + 3) + 2) (by omega) (ins_bound_store (k := k) i i.isLt)
    simpa [storeL] using this
  obtain ⟨hA1, hA2⟩ := nA_ge k
  have hB4 : (30 * (k + 3) + 2) ^ 4 ≤ (30 * (k + 3) + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine nOp _ _ (fun vs => nA k 0 * (vsize vs + 1) ^ 2) (fun vs => nA k 0 * (vsize vs + 1))
    (h.mono (fun _ h => h) (fun _ _ => rfl) ?_ ?_) _ ?_
  · intro vs hv
    obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩
    simp only [runL_pick2]
    have hj := len_bits_le_nsz ν j
    have hl := len_bits_le_nsz ν l
    have hv1 : vsize (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν) + 1 ≤ 3 * (nsz ν + 1) := by
      rw [vsize_cons, vsize_cons]; unfold nsz at *; omega
    have := (hn (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν)).trans
      (Nat.mul_le_mul_left (10 ^ 5) (Nat.pow_le_pow_left hv1 2))
    have hlen1 : (pick2L j l).length = 6 := rfl
    have hlen2 : (storeL i).length = 3 := rfl
    rw [hlen1, hlen2]
    change _ ≤ nA k 0 * (nsz ν + 1) ^ 2
    have hsq : 1 ≤ (nsz ν + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · intro vs hv
    obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩
    simp only [runL_pick2, List.headD_cons, List.tail_cons, bitsVal_bits]
    have hj := len_bits_le_nsz ν j
    have hl := len_bits_le_nsz ν l
    have hgl := hg (ν j) (ν l)
    have hv1 : vsize (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν) + 1 ≤ 3 * (nsz ν + 1) := by
      rw [vsize_cons, vsize_cons]; unfold nsz at *; omega
    have hv2 : vsize (Nat.bits (g (ν j) (ν l)) :: encN ν) + 1 ≤ 3 * (nsz ν + 1) := by
      rw [vsize_cons]; unfold nsz at *; omega
    change max _ (max _ _) ≤ nA k 0 * (nsz ν + 1)
    refine max_le ?_ (max_le ?_ ?_)
    · exact Nat.mul_le_mul_right _ (hbp.trans hA2)
    · have := hs (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν)
      nlinarith
    · have h1 := Nat.mul_le_mul hbs hv2
      have h3 : 3 * (30 * (k + 3) + 2) ^ 4 ≤ (30 * (k + 3) + 2) ^ 7 := by
        have h92 : 92 ≤ 30 * (k + 3) + 2 := by omega
        have : (30 * (k + 3) + 2) ^ 7 = (30 * (k + 3) + 2) ^ 3 * (30 * (k + 3) + 2) ^ 4 := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (le_trans (show 3 ≤ 92 ^ 3 by norm_num) (Nat.pow_le_pow_left h92 3))
      have e : (30 * (k + 3) + 2) ^ 4 * (3 * (nsz ν + 1)) = (3 * (30 * (k + 3) + 2) ^ 4) * (nsz ν + 1) := by ring
      exact h1.trans ((le_of_eq e).trans (Nat.mul_le_mul_right _ (h3.trans hA2)))
  · intro ν
    simp only [runL_pick2, List.headD_cons, List.tail_cons, bitsVal_bits]
    rw [runL_store _ _ _ (by simp), encN_update]

theorem size_bits_add (a b : ℕ) : (Nat.bits (a + b)).length ≤ (Nat.bits a).length + (Nat.bits b).length + 1 := by
  simp only [Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  refine Nat.size_le.mpr ?_
  calc a + b < 2 ^ Nat.size a + 2 ^ Nat.size b := by omega
    _ ≤ 2 ^ (Nat.size a + Nat.size b + 1) := by
      have e1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega

theorem size_bits_le_of_le {a b : ℕ} (h : a ≤ b) : (Nat.bits a).length ≤ (Nat.bits b).length := by
  simp only [Nat.size_eq_bits_len]; exact Nat.size_le_size h

theorem size_bits_mul (a b : ℕ) : (Nat.bits (a * b)).length ≤ (Nat.bits a).length + (Nat.bits b).length + 1 := by
  simp only [Nat.size_eq_bits_len]
  refine Nat.size_le.mpr ?_
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ ≤ 2 ^ (Nat.size a + Nat.size b + 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **`ν i := ν j + ν l`.** -/
def nAddI (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (ν j + ν l)) (fun ν => nK (nA k 0) (nsz ν)) :=
  nBinI addN (· + ·) addN_spec (fun vs => by nlinarith) (fun vs => by omega) size_bits_add i j l

/-- **`ν i := ν j − ν l`** (truncated). -/
def nSubI (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (ν j - ν l)) (fun ν => nK (nA k 0) (nsz ν)) :=
  nBinI subN (· - ·) subN_spec (fun vs => by nlinarith) (fun vs => by omega)
    (fun a b => (size_bits_le_of_le (Nat.sub_le a b)).trans (by omega)) i j l

/-- **`ν i := ν j · ν l`.** -/
def nMulI (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (ν j * ν l)) (fun ν => nK (nA k 0) (nsz ν)) :=
  nBinI mulP (· * ·) mulP_spec (fun vs => by nlinarith) (fun vs => by omega) size_bits_mul i j l

theorem citem_eq_bits (b : Bool) : citem b = Nat.bits b.toNat := by cases b <;> simp [citem]

/-- **`ν i := [ν j < ν l]`.** -/
def nLtI (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (decide (ν j < ν l)).toNat)
      (fun ν => nK (nA k 0) (nsz ν)) :=
  nBinI ltP (fun a b => (decide (a < b)).toNat)
    (ltP_spec.mono (fun _ h => h) (fun vs _ => by rw [citem_eq_bits]) (fun _ _ => le_rfl) (fun _ _ => le_rfl))
    (fun vs => by nlinarith) (fun vs => by omega)
    (fun a b => by cases h : decide (a < b) <;> simp) i j l

/-- **An N-level operation** from a VM program with uniform bounds `C (V+1)²` steps, space `C (V+1)` on canonical
stacks. -/
def nOpK (P : VCode) (F : VS → VS) {n s : VS → ℕ} (C : ℕ) (h : Spec P (NCanon k) F n s)
    (hn : ∀ ν : Val k, n (encN ν) ≤ C * (nsz ν + 1) ^ 2) (hs : ∀ ν : Val k, s (encN ν) ≤ C * (nsz ν + 1))
    (f : Val k → Val k) (hf : ∀ ν, F (encN ν) = encN (f ν)) :
    OpImpl (NAbs k) (NInv k) f (fun ν => nK C (nsz ν)) :=
  nOp P F (fun vs => C * (vsize vs + 1) ^ 2) (fun vs => C * (vsize vs + 1))
    (h.mono (fun _ h => h) (fun _ _ => rfl)
      (fun vs hv => by obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩; exact hn ν)
      (fun vs hv => by obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩; exact hs ν)) f hf

theorem bits_ne_nil {a : ℕ} (h : a ≠ 0) : ∃ b l, Nat.bits a = b :: l := by
  rcases e : Nat.bits a with _ | ⟨b, l⟩
  · exact absurd ((bits_eq_nil_iff _).1 e) h
  · exact ⟨b, l, rfl⟩

theorem kBit_bits (a : ℕ) (t : VS) : kBit (vhead (Nat.bits a :: t)) = decide (a ≠ 0) := by
  by_cases h : a = 0
  · subst h; simp [vhead, kBit]
  · obtain ⟨b, l, e⟩ := bits_ne_nil h
    rw [e]; simp [vhead, kBit, h]

/-- The program of `ν i := ν j / ν l` (`sel = true`) or `ν i := ν j % ν l` (`sel = false`); division by zero
gives `0`, resp. `ν j`, as in Lean. -/
def divModP (sel : Bool) (i j l : Fin k) : VCode :=
  .seq (progL (pickL l))
    (.ite _ _ (vmTest kBit)
      (.seq (progL (pickL (j + 1))) (.seq divmodP (progL ((if sel then [.roll 1, .drop] else [.drop]) ++ storeL i))))
      (progL ((if sel then [.drop, .push []] else .drop :: pickL j) ++ storeL i)))

theorem ins_bound_sel {k : ℕ} (sel : Bool) (i : Fin k) :
    ∀ x ∈ (if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i,
      x.spc ≤ 30 * (k + 3) + 2 ∧ x.grow ≤ 30 * (k + 3) + 2 := by
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with hx | hx
  · cases sel <;> simp at hx <;> rcases hx with rfl | rfl <;> simp [Ins.spc, Ins.grow] <;> omega
  · exact ins_bound_store (k := k) i i.isLt x hx

theorem ins_bound_zero {k : ℕ} (sel : Bool) (i j : Fin k) :
    ∀ x ∈ (if sel then [Ins.drop, .push []] else .drop :: pickL j) ++ storeL i,
      x.spc ≤ 30 * (k + 3) + 2 ∧ x.grow ≤ 30 * (k + 3) + 2 := by
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with hx | hx
  · cases sel
    · simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [Ins.spc, Ins.grow]
      · exact ins_bound_pick (k := k) j (by omega) x hx
    · simp at hx; rcases hx with rfl | rfl <;> simp [Ins.spc, Ins.grow] <;> omega
  · exact ins_bound_store (k := k) i i.isLt x hx

/-- The result of `divModP`. -/
def divModF (sel : Bool) (a b : ℕ) : ℕ := if sel then a / b else a % b

theorem size_divModF (sel : Bool) (a b : ℕ) : (Nat.bits (divModF sel a b)).length ≤ (Nat.bits a).length := by
  unfold divModF
  cases sel
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact size_bits_le_of_le (Nat.mod_le a b)
  · exact size_bits_le_of_le (Nat.div_le_self a b)

theorem vsize_cons_bits_le {k : ℕ} (ν : Val k) (a : ℕ) (ha : (Nat.bits a).length + 1 ≤ nsz ν) :
    vsize (Nat.bits a :: encN ν) ≤ 2 * nsz ν := by
  rw [vsize_cons]; unfold nsz at *; omega

theorem divModP_spec (sel : Bool) (i j l : Fin k) :
    Spec (divModP sel i j l) (NCanon k)
      (fun vs => encN (Function.update (decN k vs) i (divModF sel (decN k vs j) (decN k vs l))))
      (fun vs => nA k 0 * (vsize vs + 1) ^ 2) (fun vs => nA k 0 * (vsize vs + 1)) := by
  obtain ⟨hA1, hA2⟩ := nA_ge k
  have hB : 92 ≤ 30 * (k + 3) + 2 := by omega
  -- the nonzero branch
  have hnz := (Spec.progLin (pickL (j + 1)) (fun vs => ∃ ν : Val k, vs = Nat.bits (ν l) :: encN ν ∧ ν l ≠ 0)).seq
    (divmodP_spec.seq (Spec.progLin ((if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i) (fun _ => True))
      (fun _ _ => trivial))
    (fun vs hv => by
      obtain ⟨ν, rfl, hl⟩ := hv
      rw [runL_pick _ _ (by simp)]
      simp only [List.getElem_cons_succ, getElem_encN, List.length_cons, List.headD_cons, List.tail_cons,
        bitsVal_bits]
      exact ⟨by omega, Nat.pos_of_ne_zero hl⟩)
  have hbs1 : spB ((if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i) ≤ (30 * (k + 3) + 2) ^ 6 := by
    have := spB_le_pow _ _ (by omega) (ins_bound_sel (k := k) sel i)
    refine this.trans (Nat.pow_le_pow_right (by omega) ?_)
    cases sel <;> simp [storeL]
  have hbp1 : spB (pickL (j + 1)) ≤ (30 * (k + 3) + 2) ^ 4 := by
    have := spB_le_pow _ _ (by omega) (ins_bound_pick (k := k) (j + 1) (by omega))
    simpa [pickL] using this
  have h1 : Spec (.seq (progL (pickL (j + 1))) (.seq divmodP
        (progL ((if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i))))
      (fun vs => ∃ ν : Val k, vs = Nat.bits (ν l) :: encN ν ∧ ν l ≠ 0)
      (fun vs => encN (Function.update (decN k vs.tail) i (divModF sel (decN k vs.tail j) (decN k vs.tail l))))
      (fun vs => nA k 0 * (vsize vs.tail + 1) ^ 2 / 2) (fun vs => nA k 0 * (vsize vs.tail + 1)) := by
    refine hnz.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
    · obtain ⟨ν, rfl, hl⟩ := hv
      rw [runL_pick _ _ (by simp)]
      simp only [List.getElem_cons_succ, getElem_encN, List.headD_cons, List.tail_cons, bitsVal_bits,
        decN_encN]
      cases sel
      · simp only [Bool.false_eq_true, if_false, List.cons_append, runL_cons, Ins.sem, List.tail_cons,
          List.nil_append]
        rw [runL_store _ _ _ (by simp), encN_update]; rfl
      · simp only [if_true, List.cons_append, runL_cons, Ins.sem, List.tail_cons, rollV_one, List.nil_append]
        rw [runL_store _ _ _ (by simp), encN_update]; rfl
    · obtain ⟨ν, rfl, hl⟩ := hv
      rw [runL_pick _ _ (by simp)]
      simp only [List.getElem_cons_succ, getElem_encN, List.tail_cons, Fin.eta]
      have hj := len_bits_le_nsz ν j
      have hl' := len_bits_le_nsz ν l
      have hv1 : vsize (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν) + 1 ≤ 3 * (nsz ν + 1) := by
        rw [vsize_cons, vsize_cons]; unfold nsz at *; omega
      have := Nat.mul_le_mul_left (100000) (Nat.pow_le_pow_left hv1 2)
      have hlen : (pickL (j + 1)).length = 3 := rfl
      rw [hlen]
      change _ ≤ nA k 0 * (nsz ν + 1) ^ 2 / 2
      have hsq : 1 ≤ (nsz ν + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hl2 : ((if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i).length ≤ 5 := by
        cases sel <;> simp [storeL]
      have : 2 * (3 + 2 + (100000 * (vsize (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν) + 1) ^ 2 +
          (((if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i).length + 2))) ≤ nA k 0 * (nsz ν + 1) ^ 2 := by
        nlinarith
      omega
    · obtain ⟨ν, rfl, hl⟩ := hv
      rw [runL_pick _ _ (by simp)]
      simp only [List.getElem_cons_succ, getElem_encN, List.tail_cons, List.headD_cons, bitsVal_bits, Fin.eta]
      have hj := len_bits_le_nsz ν j
      have hl' := len_bits_le_nsz ν l
      have hv0 : vsize (Nat.bits (ν l) :: encN ν) + 1 ≤ 2 * (nsz ν + 1) := by
        rw [vsize_cons]; unfold nsz at *; omega
      have hv1 : vsize (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν) + 1 ≤ 3 * (nsz ν + 1) := by
        rw [vsize_cons, vsize_cons]; unfold nsz at *; omega
      have hq := size_divModF true (ν j) (ν l)
      have hr := size_divModF false (ν j) (ν l)
      simp only [divModF, if_true, Bool.false_eq_true, if_false] at hq hr
      have hv2 : vsize (Nat.bits (ν j / ν l) :: Nat.bits (ν j % ν l) :: encN ν) + 1 ≤ 3 * (nsz ν + 1) := by
        rw [vsize_cons, vsize_cons]; unfold nsz at *; omega
      change max _ (max _ _) ≤ nA k 0 * (nsz ν + 1)
      have e7 : (30 * (k + 3) + 2) ^ 4 * 3 ≤ (30 * (k + 3) + 2) ^ 7 := by
        have : (30 * (k + 3) + 2) ^ 7 = (30 * (k + 3) + 2) ^ 4 * (30 * (k + 3) + 2) ^ 3 := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (le_trans (show 3 ≤ 92 ^ 3 by norm_num) (Nat.pow_le_pow_left hB 3))
      have e12 : (30 * (k + 3) + 2) ^ 6 * 3 ≤ nA k 0 := by
        unfold nA
        have : (30 * (k + 3) + 0 + 2) ^ 12 = (30 * (k + 3) + 2) ^ 6 * (30 * (k + 3) + 2) ^ 6 := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (le_trans (show 3 ≤ 92 ^ 6 by norm_num) (Nat.pow_le_pow_left hB 6))
      refine max_le ?_ (max_le ?_ ?_)
      · calc spB (pickL (j + 1)) * (vsize (Nat.bits (ν l) :: encN ν) + 1)
            ≤ (30 * (k + 3) + 2) ^ 4 * (2 * (nsz ν + 1)) := Nat.mul_le_mul hbp1 hv0
          _ ≤ (30 * (k + 3) + 2) ^ 4 * 3 * (nsz ν + 1) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
          _ ≤ nA k 0 * (nsz ν + 1) := Nat.mul_le_mul_right _ (e7.trans hA2)
      · calc 100000000 * (vsize (Nat.bits (ν j) :: Nat.bits (ν l) :: encN ν) + 1)
            ≤ 100000000 * (3 * (nsz ν + 1)) := Nat.mul_le_mul_left _ hv1
          _ = 300000000 * (nsz ν + 1) := by ring
          _ ≤ nA k 0 * (nsz ν + 1) := Nat.mul_le_mul_right _ (by omega)
      · calc spB ((if sel then [Ins.roll 1, .drop] else [.drop]) ++ storeL i) *
              (vsize (Nat.bits (ν j / ν l) :: Nat.bits (ν j % ν l) :: encN ν) + 1)
            ≤ (30 * (k + 3) + 2) ^ 6 * (3 * (nsz ν + 1)) := Nat.mul_le_mul hbs1 hv2
          _ = (30 * (k + 3) + 2) ^ 6 * 3 * (nsz ν + 1) := by ring
          _ ≤ nA k 0 * (nsz ν + 1) := Nat.mul_le_mul_right _ e12
  -- the zero branch
  have hbs2 : spB ((if sel then [Ins.drop, .push []] else .drop :: pickL j) ++ storeL i) ≤ (30 * (k + 3) + 2) ^ 8 := by
    have := spB_le_pow _ _ (by omega) (ins_bound_zero (k := k) sel i j)
    refine this.trans (Nat.pow_le_pow_right (by omega) ?_)
    cases sel <;> simp [storeL, pickL]
  have h2 : Spec (progL ((if sel then [Ins.drop, .push []] else .drop :: pickL j) ++ storeL i))
      (fun vs => ∃ ν : Val k, vs = Nat.bits (ν l) :: encN ν ∧ ν l = 0)
      (fun vs => encN (Function.update (decN k vs.tail) i (divModF sel (decN k vs.tail j) (decN k vs.tail l))))
      (fun vs => nA k 0 * (vsize vs.tail + 1) ^ 2 / 2) (fun vs => nA k 0 * (vsize vs.tail + 1)) := by
    refine (Spec.progLin _ _).mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
    · obtain ⟨ν, rfl, hl⟩ := hv
      simp only [List.tail_cons, decN_encN, hl]
      cases sel
      · simp only [Bool.false_eq_true, if_false, List.cons_append, runL_cons, Ins.sem, List.tail_cons]
        rw [runL_append, runL_pick _ _ (by simp), getElem_encN, runL_store _ _ _ (by simp), encN_update]
        simp [divModF]
      · simp only [if_true, List.cons_append, runL_cons, Ins.sem, List.tail_cons, List.nil_append]
        rw [runL_store _ _ _ (by simp), encN_update]
        simp [divModF]
    · obtain ⟨ν, rfl, hl⟩ := hv
      simp only [List.tail_cons]
      have hsq : 1 ≤ (vsize (encN ν) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hl2 : ((if sel then [Ins.drop, .push []] else .drop :: pickL j) ++ storeL i).length ≤ 7 := by
        cases sel <;> simp [storeL, pickL]
      have : 2 * 9 ≤ nA k 0 * (vsize (encN ν) + 1) ^ 2 := le_trans (by omega) (Nat.le_mul_of_pos_right _ hsq)
      omega
    · obtain ⟨ν, rfl, hl⟩ := hv
      simp only [List.tail_cons]
      have hl' := len_bits_le_nsz ν l
      have hv0 : vsize (Nat.bits (ν l) :: encN ν) + 1 ≤ 2 * (nsz ν + 1) := by
        rw [vsize_cons]; unfold nsz at *; omega
      have e8 : (30 * (k + 3) + 2) ^ 8 * 2 ≤ nA k 0 := by
        unfold nA
        have : (30 * (k + 3) + 0 + 2) ^ 12 = (30 * (k + 3) + 2) ^ 8 * (30 * (k + 3) + 2) ^ 4 := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (le_trans (show 2 ≤ 92 ^ 4 by norm_num) (Nat.pow_le_pow_left hB 4))
      calc spB ((if sel then [Ins.drop, .push []] else .drop :: pickL j) ++ storeL i) *
            (vsize (Nat.bits (ν l) :: encN ν) + 1)
          ≤ (30 * (k + 3) + 2) ^ 8 * (2 * (nsz ν + 1)) := Nat.mul_le_mul hbs2 hv0
        _ = (30 * (k + 3) + 2) ^ 8 * 2 * (nsz ν + 1) := by ring
        _ ≤ nA k 0 * (vsize (encN ν) + 1) := Nat.mul_le_mul_right _ e8
  -- the test, then the whole
  have hite := Spec.ite (pre := fun vs => ∃ ν : Val k, vs = Nat.bits (ν l) :: encN ν) kBit h1 h2
    (fun vs hv hk => by
      obtain ⟨ν, rfl⟩ := hv
      rw [kBit_bits] at hk
      exact ⟨ν, rfl, by simpa using hk⟩)
    (fun vs hv hk => by
      obtain ⟨ν, rfl⟩ := hv
      rw [kBit_bits] at hk
      exact ⟨ν, rfl, by simpa using hk⟩)
  have hall := (Spec.progLin (pickL l) (NCanon k)).seq hite (fun vs hv => by
    obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩
    rw [runL_pick _ _ (by simp), getElem_encN]
    exact ⟨ν, by simp⟩)
  have hbp : spB (pickL l) ≤ (30 * (k + 3) + 2) ^ 4 := by
    have := spB_le_pow _ _ (by omega) (ins_bound_pick (k := k) l (by omega))
    simpa [pickL] using this
  refine hall.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩
    rw [runL_pick _ _ (by simp), getElem_encN]
    simp only [List.tail_cons, Fin.eta, decN_encN, ite_self]
  · obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩
    rw [runL_pick _ _ (by simp), getElem_encN]
    simp only [List.tail_cons, Fin.eta, ite_self]
    have hsq : 1 ≤ (vsize (encN ν) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hlen : (pickL l).length = 3 := rfl
    rw [hlen]
    have : 2 * 6 ≤ nA k 0 * (vsize (encN ν) + 1) ^ 2 := le_trans (by omega) (Nat.le_mul_of_pos_right _ hsq)
    first | omega | (split_ifs <;> omega)
  · obtain ⟨ν, rfl⟩ : ∃ ν : Val k, vs = encN ν := ⟨_, hv⟩
    rw [runL_pick _ _ (by simp), getElem_encN]
    simp only [List.tail_cons, Fin.eta, ite_self]
    have hl' := len_bits_le_nsz ν l
    have hv0 : vsize (Nat.bits (ν l) :: encN ν) + 1 ≤ 2 * (vsize (encN ν) + 1) := by
      rw [vsize_cons]; unfold nsz at *; omega
    have e7 : (30 * (k + 3) + 2) ^ 4 * 2 ≤ nA k 0 := by
      have : (30 * (k + 3) + 2) ^ 7 = (30 * (k + 3) + 2) ^ 4 * (30 * (k + 3) + 2) ^ 3 := by ring
      refine le_trans ?_ hA2
      rw [this]; exact Nat.mul_le_mul_left _ (le_trans (show 2 ≤ 92 ^ 3 by norm_num) (Nat.pow_le_pow_left hB 3))
    refine max_le ?_ (max_le ?_ ?_)
    · calc spB (pickL l) * (vsize (encN ν) + 1) ≤ (30 * (k + 3) + 2) ^ 4 * 2 * (vsize (encN ν) + 1) :=
            Nat.mul_le_mul_right _ (hbp.trans (by omega))
        _ ≤ nA k 0 * (vsize (encN ν) + 1) := Nat.mul_le_mul_right _ e7
    · have : 2 ≤ nA k 0 := by omega
      nlinarith
    · first | exact le_rfl | (split_ifs <;> exact le_rfl)

/-- **`ν i := ν j / ν l`** (`0` if `ν l = 0`). -/
def nDivI (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (ν j / ν l)) (fun ν => nK (nA k 0) (nsz ν)) :=
  nOpK (divModP true i j l) _ (nA k 0) (divModP_spec true i j l) (fun _ => le_rfl) (fun _ => le_rfl) _
    (fun ν => by rw [decN_encN]; rfl)

/-- **`ν i := ν j % ν l`** (`ν j` if `ν l = 0`). -/
def nModI (i j l : Fin k) :
    OpImpl (NAbs k) (NInv k) (fun ν => Function.update ν i (ν j % ν l)) (fun ν => nK (nA k 0) (nsz ν)) :=
  nOpK (divModP false i j l) _ (nA k 0) (divModP_spec false i j l) (fun _ => le_rfl) (fun _ => le_rfl) _
    (fun ν => by rw [decN_encN]; rfl)

/-! ### The coin -/

/-- After the coin: canonicalize the coin item and store it into variable `i`. -/
def coinStore (i : Fin k) : VCode := .seq trimP (progL (storeL i))

theorem coinStore_spec (i : Fin k) :
    Spec (coinStore i) (fun vs => ∃ (ν : Val k) (b : Bool), vs = [b] :: encN ν)
      (fun vs => encN (Function.update (decN k vs.tail) i (bitsVal (vs.headD []))))
      (fun vs => nA k 0 * (vsize vs + 1) ^ 2) (fun vs => nA k 0 * (vsize vs + 1)) := by
  obtain ⟨hA1, hA2⟩ := nA_ge k
  have hbs : spB (storeL i) ≤ (30 * (k + 3) + 2) ^ 4 := by
    have := spB_le_pow (storeL i) (30 * (k + 3) + 2) (by omega) (ins_bound_store (k := k) i i.isLt)
    simpa [storeL] using this
  have h := trimP_spec.seq (Spec.progLin (storeL i) (fun _ => True)) (fun _ _ => trivial)
  refine h.mono (fun vs hv => by obtain ⟨ν, b, rfl⟩ := hv; simp) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · obtain ⟨ν, b, rfl⟩ := hv
    simp only [List.headD_cons, List.tail_cons, decN_encN]
    rw [trimF_eq_bits, runL_store _ _ _ (by simp), encN_update]
  · obtain ⟨ν, b, rfl⟩ := hv
    have hsq : 1 ≤ (vsize ([b] :: encN ν) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hlen : (storeL i).length = 3 := rfl
    simp only [hlen]
    have : 4 * (vsize ([b] :: encN ν) + 1) + 6 + (3 + 2) ≤ 15 * (vsize ([b] :: encN ν) + 1) ^ 2 := by nlinarith
    have h15 : 15 ≤ nA k 0 := by omega
    exact this.trans (Nat.mul_le_mul_right _ h15)
  · obtain ⟨ν, b, rfl⟩ := hv
    simp only [List.headD_cons, List.tail_cons]
    rw [trimF_eq_bits]
    have hb : (Nat.bits (bitsVal [b])).length ≤ 1 := by cases b <;> simp [bitsVal]
    have hv2 : vsize (Nat.bits (bitsVal [b]) :: encN ν) + 1 ≤ vsize ([b] :: encN ν) + 1 := by
      rw [vsize_cons, vsize_cons]; simp only [List.length_singleton]; omega
    refine max_le ?_ ?_
    · have : 2 ≤ nA k 0 := by omega
      nlinarith
    · have e4 : (30 * (k + 3) + 2) ^ 4 ≤ nA k 0 :=
        le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hA2
      exact Nat.mul_le_mul (hbs.trans e4) hv2

/-- The VM program of the coin into variable `i`. -/
def coinP (i : Fin k) : VCode := .seq (.rnd _ _ vcoinI) (coinStore i)

/-- **`ν i := coin`** at level N. -/
def nCoinI (i : Fin k) :
    RndImpl (NAbs k) (NInv k) (fun b ν => Function.update ν i b.toNat)
      (fun ν => 2 * U (nsz ν + 1) + 2 + nK (nA k 0) (nsz ν + 2)) :=
  ACode.liftRnd (coinP i) (decN k) (NCanon k) (fun b vs => encN (Function.update (decN k vs) i b.toNat)) _ _
    (fun a ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val k, a = encN ν := ⟨_, ha⟩
      have hd := coinStore_spec (k := k) i
      have hpt : ∀ b : Bool, IsPt ((coinStore i).aden ([b] :: encN ν))
          (encN (Function.update ν i b.toNat)) := fun b => by
        have := (hd ([b] :: encN ν) ⟨ν, b, rfl⟩).1
        simp only [List.tail_cons, List.headD_cons, decN_encN] at this
        rwa [show bitsVal [b] = b.toNat by cases b <;> rfl] at this
      have hc : ∀ b : Bool, ((coinStore i).aden ([b] :: encN ν)).cost 0 ≤ nK (nA k 0) (nsz ν + 2) := fun b => by
        refine (hd ([b] :: encN ν) ⟨ν, b, rfl⟩).2.trans ?_
        have : vsize ([b] :: encN ν) = nsz ν + 2 := by rw [vsize_cons]; unfold nsz; simp; omega
        beta_reduce
        rw [this]; exact le_rfl
      refine ⟨fun G => ?_, ?_⟩
      · simp only [coinP, ACode.aden]
        rw [tsum_bind, tsum_work, tsum_coin, tsum_rpure, tsum_rpure, (hpt false) G, (hpt true) G, decN_encN]
      · simp only [coinP, ACode.aden]
        rw [cost_bind, ACode.cost_bind_work0, cost_bind, cost_coin, tsum_work, tsum_coin, tsum_rpure, tsum_rpure,
          tsum_fintype, Fintype.sum_bool]
        simp only [cost_pure, mul_zero, add_zero, decN_encN]
        calc ((2 * U (vsize (encN ν) + 1) + 1 : ℕ) : ℝ≥0∞) + 1 +
              (2⁻¹ * ((coinStore i).aden ([false] :: encN ν)).cost 0 +
                2⁻¹ * ((coinStore i).aden ([true] :: encN ν)).cost 0)
            ≤ ((2 * U (vsize (encN ν) + 1) + 1 : ℕ) : ℝ≥0∞) + 1 +
              (2⁻¹ * (nK (nA k 0) (nsz ν + 2) : ℝ≥0∞) + 2⁻¹ * (nK (nA k 0) (nsz ν + 2) : ℝ≥0∞)) := by
                gcongr
                · exact hc false
                · exact hc true
          _ = ((2 * U (nsz ν + 1) + 2 + nK (nA k 0) (nsz ν + 2) : ℕ) : ℝ≥0∞) := by
                rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
                push_cast; unfold nsz; ring)
    (fun a b ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val k, a = encN ν := ⟨_, ha⟩
      exact nCanon_encN _)
    (fun a b ha => by
      obtain ⟨ν, rfl⟩ : ∃ ν : Val k, a = encN ν := ⟨_, ha⟩
      rw [decN_encN, decN_encN])

end Ops

end

end RM

end RegularSampling
