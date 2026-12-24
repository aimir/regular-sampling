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

end Ops

end

end RM

end RegularSampling
