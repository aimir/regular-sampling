/-
  M5, switching samplers: the setup at a node, as a LOOP program on 24 registers.

  For each vertex `j < n`: the residual bit (`E`'s bit `j` is 0), the residual degree `y_j` (the residual-degree
  program `rdL`, renamed into these registers), and for residual `j`: `y_j` copies of `j` appended to the owner array
  (base `n + 1`), and the sums `M₂ = Σ y(y − 1)`, `Σ (y(y − 1))²`, the largest degree and the number of residual
  vertices. Then `⌊log₂ m⌋` and the cap `J = ⌈M₂² / M²⌉ + log m`.
-/
import RegularSampling.Full.FBKit
import RegularSampling.Graph.OwnerList
import RegularSampling.Machine.RM.NodeResDeg
import RegularSampling.Full.ClsLeaf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- The setup's registers: the node's n, d, E, A; the residual-degree program's vertex, result and scratch; the owner array, its base, the number of points, the running power, the residual bit, the power 2^j, the sums M2 and squares, the largest degree, the number of residual vertices, two temporaries. -/
def sS (n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 : ℕ) : Fin 24 → ℕ := ![n, d, E, A, j, res, cnt, b1, b2, p1, p2, pn, own, bo, m, pw, inr, pj, m2, dl, sq, mm, t1, t2]

section sSLemmas
variable (n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 v : ℕ)
@[simp] theorem sS_0 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 0 = n := rfl
@[simp] theorem sS_1 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 1 = d := rfl
@[simp] theorem sS_2 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 2 = E := rfl
@[simp] theorem sS_3 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 3 = A := rfl
@[simp] theorem sS_4 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 4 = j := rfl
@[simp] theorem sS_5 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 5 = res := rfl
@[simp] theorem sS_6 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 6 = cnt := rfl
@[simp] theorem sS_7 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 7 = b1 := rfl
@[simp] theorem sS_8 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 8 = b2 := rfl
@[simp] theorem sS_9 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 9 = p1 := rfl
@[simp] theorem sS_10 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 10 = p2 := rfl
@[simp] theorem sS_11 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 11 = pn := rfl
@[simp] theorem sS_12 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 12 = own := rfl
@[simp] theorem sS_13 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 13 = bo := rfl
@[simp] theorem sS_14 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 14 = m := rfl
@[simp] theorem sS_15 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 15 = pw := rfl
@[simp] theorem sS_16 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 16 = inr := rfl
@[simp] theorem sS_17 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 17 = pj := rfl
@[simp] theorem sS_18 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 18 = m2 := rfl
@[simp] theorem sS_19 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 19 = dl := rfl
@[simp] theorem sS_20 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 20 = sq := rfl
@[simp] theorem sS_21 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 21 = mm := rfl
@[simp] theorem sS_22 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 22 = t1 := rfl
@[simp] theorem sS_23 : sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 23 = t2 := rfl
@[simp] theorem sS_u0 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 0 v = sS v d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u1 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 1 v = sS n v E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u2 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 2 v = sS n d v A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u3 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 3 v = sS n d E v j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u4 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 4 v = sS n d E A v res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u5 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 5 v = sS n d E A j v cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u6 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 6 v = sS n d E A j res v b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u7 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 7 v = sS n d E A j res cnt v b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u8 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 8 v = sS n d E A j res cnt b1 v p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u9 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 9 v = sS n d E A j res cnt b1 b2 v p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u10 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 10 v = sS n d E A j res cnt b1 b2 p1 v pn own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u11 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 11 v = sS n d E A j res cnt b1 b2 p1 p2 v own bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u12 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 12 v = sS n d E A j res cnt b1 b2 p1 p2 pn v bo m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u13 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 13 v = sS n d E A j res cnt b1 b2 p1 p2 pn own v m pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u14 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 14 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo v pw inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u15 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 15 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m v inr pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u16 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 16 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw v pj m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u17 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 17 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr v m2 dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u18 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 18 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj v dl sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u19 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 19 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 v sq mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u20 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 20 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl v mm t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u21 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 21 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq v t1 t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u22 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 22 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm v t2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem sS_u23 : Function.update (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) 23 v = sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 v := by
  funext j; fin_cases j <;> rfl
end sSLemmas


/-! ### The program -/

/-- The residual-degree program's registers among the setup's. -/
def rdF : Fin 12 → Fin 24 := fun i => ⟨i.val, by omega⟩

theorem rdF_inj : Function.Injective rdF := fun a b h => Fin.ext (by simpa [rdF] using congrArg Fin.val h)

/-- `inr := [bit j of E is 0]`. -/
def svPre : LS 24 := .assign 16 (eeqz (emod (ediv (ev 2) (ev 17)) (ec 2)))

/-- Append `j` to the owner array. -/
def sApp : LS 24 :=
  .seq (.assign 12 (eadd (ev 12) (emul (ev 4) (ev 15)))) (.seq (.assign 15 (emul (ev 15) (ev 13)))
    (.assign 14 (eadd (ev 14) (ec 1))))

/-- Accumulate the sums. -/
def sAcc : LS 24 :=
  .seq (.assign 22 (emul (ev 5) (esub (ev 5) (ec 1)))) (.seq (.assign 18 (eadd (ev 18) (ev 22)))
    (.seq (.assign 20 (eadd (ev 20) (emul (ev 22) (ev 22)))) (.seq (.assign 19 (eadd (ev 19) (esub (ev 5) (ev 19))))
      (.seq (.assign 21 (eadd (ev 21) (ec 1))) (.assign 22 (ec 0))))))

/-- One vertex. -/
def sVert : LS 24 :=
  .seq svPre (.seq (rdL.rename rdF) (.seq (.ite (ev 16) (.seq (.rep (ev 5) sApp) sAcc) .skip)
    (.seq (.assign 5 (ec 0)) (.seq (.assign 17 (emul (ev 17) (ec 2))) (.seq (.assign 4 (eadd (ev 4) (ec 1)))
      (.assign 16 (ec 0)))))))

/-! ### The vertex loop's values -/

/-- The residual bit and the residual degree computed at vertex `j`. -/
def sInR (E j : ℕ) : Bool := decide (E / 2 ^ j % 2 = 0)
def sY (n d E A j : ℕ) : ℕ := d - rdC E A n j n

/-- The sums over the residual vertices below `J`. -/
def accM2 (inR : ℕ → Bool) (y : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ Finset.range J, if inR j then y j * (y j - 1) else 0
def accSQ (inR : ℕ → Bool) (y : ℕ → ℕ) (J : ℕ) : ℕ :=
  ∑ j ∈ Finset.range J, if inR j then y j * (y j - 1) * (y j * (y j - 1)) else 0
def accDL (inR : ℕ → Bool) (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | J + 1 => if inR J then max (accDL inR y J) (y J) else accDL inR y J

/-- The owner array's entries. -/
def ownF (l : List ℕ) (p : ℕ) : ℕ := l.getD p 0

theorem arr_append_one (B : ℕ) (l : List ℕ) (x : ℕ) :
    arr B (ownF (l ++ [x])) (l.length + 1) = arr B (ownF l) l.length + x * B ^ l.length := by
  rw [arr_succ]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_range] at hp
    simp only [ownF]
    rw [List.getD_append _ _ _ _ hp]
  · simp [ownF]

/-- The state after `J` vertices. -/
def sSt (n d E A J : ℕ) : Fin 24 → ℕ :=
  sS n d E A J 0 0 0 0 0 0 0 (arr (n + 1) (ownF (ownL (sInR E) (sY n d E A) J)) (ownL (sInR E) (sY n d E A) J).length)
    (n + 1) (ownL (sInR E) (sY n d E A) J).length ((n + 1) ^ (ownL (sInR E) (sY n d E A) J).length) 0 (2 ^ J)
    (accM2 (sInR E) (sY n d E A) J) (accDL (sInR E) (sY n d E A) J) (accSQ (sInR E) (sY n d E A) J)
    (Nat.count (fun j => sInR E j = true) J) 0 0

/-! ### Value bounds -/

/-- The setup's value bound. -/
def VS (n : ℕ) : ℕ := 2 ^ (5 * (n + 2) ^ 3)

theorem le_VS {n x k : ℕ} (h : x ≤ 2 ^ k) (hk : k ≤ 5 * (n + 2) ^ 3) : x ≤ VS n :=
  h.trans (Nat.pow_le_pow_right (by omega) hk)

theorem size_VS (n : ℕ) : Nat.size (VS n) = 5 * (n + 2) ^ 3 + 1 := Nat.size_pow

theorem n1_pow_le (n k : ℕ) : (n + 1) ^ k ≤ 2 ^ (n * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) k

theorem cube_ge (n : ℕ) : n * n * (n + 1) + n + 1 ≤ (n + 2) ^ 3 := by nlinarith

/-- Register bounds of setup states. -/
theorem msz_sS_le {V : ℕ} {n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2 : ℕ}
    (h : ∀ v ∈ [n, d, E, A, j, res, cnt, b1, b2, p1, p2, pn, own, bo, m, pw, inr, pj, m2, dl, sq, mm, t1, t2], v ≤ V) :
    msz (sS n d E A j res cnt b1 b2 p1 p2 pn own bo m pw inr pj m2 dl sq mm t1 t2) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [sS] <;> exact h _ (by simp)

theorem sY_le (n d E A j : ℕ) : sY n d E A j ≤ d := Nat.sub_le _ _

theorem length_ownL_le (inR : ℕ → Bool) (y : ℕ → ℕ) (d : ℕ) (hy : ∀ j, y j ≤ d) :
    ∀ J, (ownL inR y J).length ≤ J * d
  | 0 => by simp [ownL]
  | J + 1 => by
    rw [length_ownL_succ]
    have := length_ownL_le inR y d hy J
    have := hy J
    split_ifs <;> nlinarith

theorem mem_ownL {inR : ℕ → Bool} {y : ℕ → ℕ} {J x : ℕ} (h : x ∈ ownL inR y J) : x < J := by
  simp only [ownL, List.mem_flatMap, List.mem_range] at h
  obtain ⟨j, hj, hx⟩ := h
  split_ifs at hx
  · rw [List.eq_of_mem_replicate hx]; exact hj
  · simp at hx

theorem ownF_lt {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x < B) (hB : 0 < B) : ∀ p < l.length, ownF l p < B := by
  intro p hp
  simp only [ownF, List.getD_eq_getElem _ _ hp]
  exact hl _ (List.getElem_mem hp)

/-- The bounds a setup state's values satisfy. -/
structure SBnd (n d E A : ℕ) : Prop where
  hd : d ≤ n
  hE : E < 2 ^ n
  hA : A < 2 ^ (n * n)

theorem SBnd.pow_le {n d E A : ℕ} (_ : SBnd n d E A) {k : ℕ} (hk : k ≤ n * n + 1) : (n + 1) ^ k ≤ VS n :=
  le_VS (n1_pow_le n k) (by nlinarith [cube_ge n])

theorem SBnd.n_le {n d E A : ℕ} (_ : SBnd n d E A) : 2 ^ (n + 1) ≤ VS n :=
  le_VS le_rfl (by nlinarith [cube_ge n])

/-- One append, as a run. -/
theorem run_sApp {n d E A : ℕ} (hb : SBnd n d E A) {J y : ℕ} (l : List ℕ) {pj m2 dl sq mm : ℕ}
    (hJ : J < n) (hl : ∀ x ∈ l, x < n) (hlen : l.length + 1 ≤ n * n + 1)
    (hv : ∀ v ∈ [y, pj, m2, dl, sq, mm], v ≤ VS n) :
    LS.Run sApp (sS n d E A J y 0 0 0 0 0 0 (arr (n + 1) (ownF l) l.length) (n + 1) l.length ((n + 1) ^ l.length) 1
        pj m2 dl sq mm 0 0)
      (sS n d E A J y 0 0 0 0 0 0 (arr (n + 1) (ownF (l ++ [J])) (l ++ [J]).length) (n + 1) (l ++ [J]).length
        ((n + 1) ^ (l ++ [J]).length) 1 pj m2 dl sq mm 0 0) 30 (Nat.size (VS n)) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨hy, hpj, hm2, hdl, hsq, hmm⟩ := hv
  have hnV := hb.n_le
  have h2n : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le
  have hEV : E ≤ VS n := le_VS hb.hE.le (by nlinarith [cube_ge n])
  have hAV : A ≤ VS n := le_VS hb.hA.le (by nlinarith [cube_ge n])
  have hdV : d ≤ VS n := by have := hb.hd; omega
  have hP := hb.pow_le (k := l.length) (by omega)
  have hP1 := hb.pow_le (k := l.length + 1) hlen
  have hlV : l.length + 1 ≤ VS n := (Nat.lt_pow_self (by omega : 1 < n + 1)).le.trans hP1
  have hent : ∀ p < l.length, ownF l p < n + 1 := ownF_lt (fun x hx => by have := hl x hx; omega) (by omega)
  have hown := arr_le hent (by omega)
  have hnext : arr (n + 1) (ownF l) l.length + J * (n + 1) ^ l.length = arr (n + 1) (ownF (l ++ [J])) (l.length + 1) := by
    rw [arr_append_one]
  have hnextV : arr (n + 1) (ownF (l ++ [J])) (l.length + 1) ≤ VS n := by
    rw [← hnext]
    calc arr (n + 1) (ownF l) l.length + J * (n + 1) ^ l.length ≤ (n + 1) ^ l.length + n * (n + 1) ^ l.length :=
          by gcongr
      _ = (n + 1) ^ (l.length + 1) := by ring
      _ ≤ VS n := hP1
  have a1 := LS.Run.assign (W := Nat.size (VS n)) 12 (eadd (ev 12) (emul (ev 4) (ev 15)))
    (σ := sS n d E A J y 0 0 0 0 0 0 (arr (n + 1) (ownF l) l.length) (n + 1) l.length ((n + 1) ^ l.length) 1 pj m2 dl sq
      mm 0 0) (msz_sS_le (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; first | omega | exact hown.le.trans hP | exact hP)))
  simp only [eadd_eval, emul_eval, ev_eval, sS_12, sS_4, sS_15, sS_u12, hnext] at a1
  have a2 := LS.Run.assign (W := Nat.size (VS n)) 15 (emul (ev 15) (ev 13))
    (σ := sS n d E A J y 0 0 0 0 0 0 (arr (n + 1) (ownF (l ++ [J])) (l.length + 1)) (n + 1) l.length
      ((n + 1) ^ l.length) 1 pj m2 dl sq mm 0 0) (msz_sS_le (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; first | omega | exact hnextV | exact hP | exact hP1)))
  simp only [emul_eval, ev_eval, sS_15, sS_13, sS_u15, ← pow_succ] at a2
  have a3 := LS.Run.assign (W := Nat.size (VS n)) 14 (eadd (ev 14) (ec 1))
    (σ := sS n d E A J y 0 0 0 0 0 0 (arr (n + 1) (ownF (l ++ [J])) (l.length + 1)) (n + 1) l.length
      ((n + 1) ^ (l.length + 1)) 1 pj m2 dl sq mm 0 0) (msz_sS_le (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; first | omega | exact hnextV | exact hP | exact hP1)))
  simp only [eadd_eval, ev_eval, ec_eval, sS_14, sS_u14] at a3
  refine ((a1.seq (a2.seq a3)).congr_out (by simp)).mono ?_ le_rfl
  simp [eadd, emul, ev, ec, RM.LE.steps]

/-- Closing register bounds of setup states from a list of value bounds. -/
macro "svtac" H:term : tactic => `(tactic| (intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> (subst hh; first | omega | exact $H _ (by simp))))

/-- The sums, as a run. -/
theorem run_sAcc {n d E A J y own m pw pj m2 dl sq mm : ℕ}
    (hv : ∀ v ∈ [n, d, E, A, J, y, own, n + 1, m, pw, pj, m2, dl, sq, mm, y * (y - 1), m2 + y * (y - 1),
      sq + y * (y - 1) * (y * (y - 1)), max dl y, mm + 1], v ≤ VS n) :
    LS.Run sAcc (sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj m2 dl sq mm 0 0)
      (sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj (m2 + y * (y - 1)) (max dl y)
        (sq + y * (y - 1) * (y * (y - 1))) (mm + 1) 0 0) 60 (Nat.size (VS n)) := by
  have h1 : (1 : ℕ) ≤ VS n := Nat.one_le_two_pow
  have a1 := LS.Run.assign (W := Nat.size (VS n)) 22 (emul (ev 5) (esub (ev 5) (ec 1)))
    (σ := sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj m2 dl sq mm 0 0) (msz_sS_le (by svtac hv))
  simp only [emul_eval, esub_eval, ev_eval, ec_eval, sS_5, sS_u22] at a1
  have a2 := LS.Run.assign (W := Nat.size (VS n)) 18 (eadd (ev 18) (ev 22))
    (σ := sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj m2 dl sq mm (y * (y - 1)) 0) (msz_sS_le (by svtac hv))
  simp only [eadd_eval, ev_eval, sS_18, sS_22, sS_u18] at a2
  have a3 := LS.Run.assign (W := Nat.size (VS n)) 20 (eadd (ev 20) (emul (ev 22) (ev 22)))
    (σ := sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj (m2 + y * (y - 1)) dl sq mm (y * (y - 1)) 0)
    (msz_sS_le (by svtac hv))
  simp only [eadd_eval, emul_eval, ev_eval, sS_20, sS_22, sS_u20] at a3
  have a4 := LS.Run.assign (W := Nat.size (VS n)) 19 (eadd (ev 19) (esub (ev 5) (ev 19)))
    (σ := sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj (m2 + y * (y - 1)) dl
      (sq + y * (y - 1) * (y * (y - 1))) mm (y * (y - 1)) 0) (msz_sS_le (by svtac hv))
  simp only [eadd_eval, esub_eval, ev_eval, sS_19, sS_5, sS_u19] at a4
  rw [show dl + (y - dl) = max dl y by omega] at a4
  have a5 := LS.Run.assign (W := Nat.size (VS n)) 21 (eadd (ev 21) (ec 1))
    (σ := sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj (m2 + y * (y - 1)) (max dl y)
      (sq + y * (y - 1) * (y * (y - 1))) mm (y * (y - 1)) 0) (msz_sS_le (by svtac hv))
  simp only [eadd_eval, ev_eval, ec_eval, sS_21, sS_u21] at a5
  have a6 := LS.Run.assign (W := Nat.size (VS n)) 22 (ec 0)
    (σ := sS n d E A J y 0 0 0 0 0 0 own (n + 1) m pw 1 pj (m2 + y * (y - 1)) (max dl y)
      (sq + y * (y - 1) * (y * (y - 1))) (mm + 1) (y * (y - 1)) 0) (msz_sS_le (by svtac hv))
  simp only [ec_eval, sS_u22] at a6
  refine (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq a6))))).mono ?_ le_rfl
  simp [eadd, emul, esub, ev, ec, RM.LE.steps]

/-! ### The vertex loop -/

theorem accM2_le (inR : ℕ → Bool) (y : ℕ → ℕ) (d : ℕ) (hy : ∀ j, y j ≤ d) :
    ∀ J, accM2 inR y J ≤ J * (d * d)
  | 0 => by simp [accM2]
  | J + 1 => by
    have ih := accM2_le inR y d hy J
    unfold accM2 at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 : y J * (y J - 1) ≤ d * d := Nat.mul_le_mul (hy J) ((Nat.sub_le _ _).trans (hy J))
    split_ifs <;> nlinarith

theorem accSQ_le (inR : ℕ → Bool) (y : ℕ → ℕ) (d : ℕ) (hy : ∀ j, y j ≤ d) :
    ∀ J, accSQ inR y J ≤ J * (d * d * (d * d))
  | 0 => by simp [accSQ]
  | J + 1 => by
    have ih := accSQ_le inR y d hy J
    unfold accSQ at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 : y J * (y J - 1) ≤ d * d := Nat.mul_le_mul (hy J) ((Nat.sub_le _ _).trans (hy J))
    have h2 : y J * (y J - 1) * (y J * (y J - 1)) ≤ d * d * (d * d) := Nat.mul_le_mul h1 h1
    split_ifs <;> nlinarith

theorem accDL_le (inR : ℕ → Bool) (y : ℕ → ℕ) (d : ℕ) (hy : ∀ j, y j ≤ d) : ∀ J, accDL inR y J ≤ d
  | 0 => by simp [accDL]
  | J + 1 => by
    have ih := accDL_le inR y d hy J
    simp only [accDL]; split_ifs
    · exact max_le ih (hy J)
    · exact ih

theorem SBnd.poly_le {n d E A : ℕ} (_ : SBnd n d E A) {x : ℕ} (hx : x ≤ (n + 1) ^ 5) : x ≤ VS n :=
  hx.trans (le_VS (n1_pow_le n 5) (by nlinarith [cube_ge n]))

theorem n5_le (n a b c d e : ℕ) (ha : a ≤ n + 1) (hb : b ≤ n + 1) (hc : c ≤ n + 1) (hd : d ≤ n + 1) (he : e ≤ n + 1) :
    a * (b * c * (d * e)) ≤ (n + 1) ^ 5 := by
  calc a * (b * c * (d * e)) ≤ (n + 1) * ((n + 1) * (n + 1) * ((n + 1) * (n + 1))) := by gcongr
    _ = (n + 1) ^ 5 := by ring

theorem n3_le (n a b c : ℕ) (ha : a ≤ n + 1) (hb : b ≤ n + 1) (hc : c ≤ n + 1) : a * (b * c) ≤ (n + 1) ^ 5 := by
  calc a * (b * c) ≤ (n + 1) * ((n + 1) * (n + 1)) := by gcongr
    _ ≤ (n + 1) ^ 5 := by
      rw [show (n + 1) * ((n + 1) * (n + 1)) = (n + 1) ^ 3 by ring]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem SBnd.n1_le {n d E A : ℕ} (hb : SBnd n d E A) : n + 1 ≤ VS n :=
  (Nat.lt_two_pow_self).le.trans hb.n_le
theorem SBnd.E_le {n d E A : ℕ} (hb : SBnd n d E A) : E ≤ VS n := le_VS hb.hE.le (by nlinarith [cube_ge n])
theorem SBnd.A_le {n d E A : ℕ} (hb : SBnd n d E A) : A ≤ VS n := le_VS hb.hA.le (by nlinarith [cube_ge n])

/-- The values of the state after `J ≤ n` vertices are below the bound. -/
structure SFacts (n d E A J : ℕ) : Prop where
  own : arr (n + 1) (ownF (ownL (sInR E) (sY n d E A) J)) (ownL (sInR E) (sY n d E A) J).length ≤ VS n
  len : (ownL (sInR E) (sY n d E A) J).length ≤ VS n
  pw : (n + 1) ^ (ownL (sInR E) (sY n d E A) J).length ≤ VS n
  m2 : accM2 (sInR E) (sY n d E A) J ≤ VS n
  sq : accSQ (sInR E) (sY n d E A) J ≤ VS n
  dl : accDL (sInR E) (sY n d E A) J ≤ n
  cnt : Nat.count (fun j => sInR E j = true) J ≤ n
  pj : 2 ^ J ≤ VS n
  lenn : (ownL (sInR E) (sY n d E A) J).length ≤ n * n
  mem : ∀ x ∈ ownL (sInR E) (sY n d E A) J, x < n

theorem sfacts {n d E A : ℕ} (hb : SBnd n d E A) {J : ℕ} (hJ : J ≤ n) : SFacts n d E A J := by
  set inR := sInR E
  set y := sY n d E A
  have hy : ∀ j, y j ≤ d := fun j => sY_le n d E A j
  have hd := hb.hd
  set L := ownL inR y J
  have hlenn : L.length ≤ n * n := (length_ownL_le inR y d hy J).trans (Nat.mul_le_mul hJ hd)
  have hmem : ∀ x ∈ L, x < n := fun x hx => (mem_ownL hx).trans_le hJ
  have hent : ∀ p < L.length, ownF L p < n + 1 := ownF_lt (fun x hx => by have := hmem x hx; omega) (by omega)
  have hP := hb.pow_le (k := L.length) (by omega)
  have hnn : n * n ≤ (n + 1) ^ 5 := by have := n3_le n 1 n n (by omega) (by omega) (by omega); simpa using this
  exact ⟨(arr_le hent (by omega)).le.trans hP, hb.poly_le (hlenn.trans hnn), hP,
    hb.poly_le ((accM2_le inR y d hy J).trans (n3_le n _ _ _ (by omega) (by omega) (by omega))),
    hb.poly_le ((accSQ_le inR y d hy J).trans (n5_le n _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega))), (accDL_le inR y d hy J).trans hd, (Nat.count_le _).trans hJ,
    le_VS (Nat.pow_le_pow_right (by omega) (by omega : J ≤ n + 1)) (by nlinarith [cube_ge n]), hlenn, hmem⟩

/-- The states within vertex `J`: after the residual bit, after the residual degree, after the owners and sums. -/
def sSt1 (n d E A J : ℕ) : Fin 24 → ℕ :=
  sS n d E A J 0 0 0 0 0 0 0 (arr (n + 1) (ownF (ownL (sInR E) (sY n d E A) J)) (ownL (sInR E) (sY n d E A) J).length)
    (n + 1) (ownL (sInR E) (sY n d E A) J).length ((n + 1) ^ (ownL (sInR E) (sY n d E A) J).length) (sInR E J).toNat
    (2 ^ J) (accM2 (sInR E) (sY n d E A) J) (accDL (sInR E) (sY n d E A) J) (accSQ (sInR E) (sY n d E A) J)
    (Nat.count (fun j => sInR E j = true) J) 0 0
def sSt2 (n d E A J : ℕ) : Fin 24 → ℕ :=
  sS n d E A J (sY n d E A J) 0 0 0 0 0 0 (arr (n + 1) (ownF (ownL (sInR E) (sY n d E A) J))
    (ownL (sInR E) (sY n d E A) J).length) (n + 1) (ownL (sInR E) (sY n d E A) J).length
    ((n + 1) ^ (ownL (sInR E) (sY n d E A) J).length) (sInR E J).toNat (2 ^ J) (accM2 (sInR E) (sY n d E A) J)
    (accDL (sInR E) (sY n d E A) J) (accSQ (sInR E) (sY n d E A) J) (Nat.count (fun j => sInR E j = true) J) 0 0
def sSt3 (n d E A J : ℕ) : Fin 24 → ℕ :=
  sS n d E A J (sY n d E A J) 0 0 0 0 0 0 (arr (n + 1) (ownF (ownL (sInR E) (sY n d E A) (J + 1)))
    (ownL (sInR E) (sY n d E A) (J + 1)).length) (n + 1) (ownL (sInR E) (sY n d E A) (J + 1)).length
    ((n + 1) ^ (ownL (sInR E) (sY n d E A) (J + 1)).length) (sInR E J).toNat (2 ^ J)
    (accM2 (sInR E) (sY n d E A) (J + 1)) (accDL (sInR E) (sY n d E A) (J + 1)) (accSQ (sInR E) (sY n d E A) (J + 1))
    (Nat.count (fun j => sInR E j = true) (J + 1)) 0 0

/-- The register bounds of the vertex states. -/
macro "sftac" : tactic => `(tactic| (apply msz_sS_le; intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> (subst hh; first | omega | assumption)))

theorem run_sV1 {n d E A : ℕ} (hb : SBnd n d E A) {J : ℕ} (hJ : J < n) :
    LS.Run svPre (sSt n d E A J) (sSt1 n d E A J) 15 (Nat.size (VS n)) := by
  have F := sfacts hb hJ.le
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -, -⟩ := F
  refine ((LS.Run.assign 16 _ (by unfold sSt; sftac)).congr_out ?_).mono ?_ le_rfl
  · simp only [sSt, sSt1, sS_u16, eeqz_eval, emod_eval, ediv_eval, ev_eval, ec_eval, sS_2, sS_17]; rfl
  · simp [eeqz, epos, elt, esub, emod, ediv, ev, ec, RM.LE.steps]

theorem run_sV2 {n d E A : ℕ} (hb : SBnd n d E A) {J : ℕ} (hJ : J < n) :
    LS.Run (rdL.rename rdF) (sSt1 n d E A J) (sSt2 n d E A J) (100 * n + 100) (Nat.size (VS n)) := by
  have F := sfacts hb hJ.le
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  have hinr : (sInR E J).toNat ≤ 1 := Bool.toNat_le _
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -, -⟩ := F
  have hW : Nat.size (VS n) = 5 * (n + 2) ^ 3 + 1 := size_VS n
  have hcomp : sSt1 n d E A J ∘ rdF = rdS n d E A J 0 0 0 0 0 0 0 := by funext i; fin_cases i <;> rfl
  have hM' : n * n + n + 1 ≤ (n + 2) ^ 3 := by nlinarith [cube_ge n]
  have hsz : ∀ x, x ≤ 2 ^ (n * n) → Nat.size x ≤ (n + 2) ^ 3 := fun x hx =>
    (Nat.size_le_size hx).trans (by rw [Nat.size_pow]; nlinarith [cube_ge n])
  have rd := LS.Run.of_mb (exec_rdL n d E A J) (steps_rdL n d E A J)
    ((mb_rdL n d E A J ((n + 2) ^ 3) hM' (hsz d (by have := Nat.lt_two_pow_self (n := n * n); nlinarith))
      (hsz E (hb.hE.le.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))) (hsz A hb.hA.le) hJ).trans
      (show 4 * (n + 2) ^ 3 + 6 ≤ Nat.size (VS n) by rw [hW]; nlinarith [cube_ge n]))
    (msz_le_size_of_le (V := VS n) (fun i => by fin_cases i <;> simp [rdS] <;> omega))
  rw [← hcomp] at rd
  have r2 := rd.rename rdF_inj ((mszOut_le_msz _).trans (by unfold sSt1; sftac))
  refine (r2.congr_out ?_).mono (by omega) le_rfl
  refine merge_eq_of rdF_inj _ _ _ (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · have hi' : 12 ≤ i.val := by
      by_contra h; exact hi ⟨i.val, by omega⟩ (Fin.ext rfl)
    have : i ∈ ({12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} : Finset (Fin 24)) := by
      revert hi'; revert i; decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; rfl)

theorem run_sV3 {n d E A : ℕ} (hb : SBnd n d E A) {J : ℕ} (hJ : J < n) :
    LS.Run (.ite (ev 16) (.seq (.rep (ev 5) sApp) sAcc) .skip) (sSt2 n d E A J) (sSt3 n d E A J) (100 + 36 * n)
      (Nat.size (VS n)) := by
  have F := sfacts hb hJ.le
  have F' := sfacts hb (J := J + 1) hJ
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  have hinr : (sInR E J).toNat ≤ 1 := Bool.toNat_le _
  unfold sSt2 sSt3
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -, fmem⟩ := F
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, -, glen, -⟩ := F'
  set inR := sInR E
  set y := sY n d E A
  have hyn : y J ≤ n := (sY_le n d E A J).trans hb.hd
  have hnn : n * n ≤ (n + 1) ^ 5 := by have := n3_le n 1 n n (by omega) (by omega) (by omega); simpa using this
  have hy1 : y J - 1 ≤ n := by omega
  have hyy : y J * (y J - 1) ≤ VS n := hb.poly_le ((Nat.mul_le_mul hyn hy1).trans hnn)
  set L := ownL inR y J with hL
  set L' := ownL inR y (J + 1) with hL'
  by_cases hin : inR J = true
  · have eL : L' = L ++ List.replicate (y J) J := by rw [hL', ownL_succ, if_pos hin]
    have em2 : accM2 inR y (J + 1) = accM2 inR y J + y J * (y J - 1) := by
      simp only [accM2, Finset.sum_range_succ, if_pos hin]
    have esq : accSQ inR y (J + 1) = accSQ inR y J + y J * (y J - 1) * (y J * (y J - 1)) := by
      simp only [accSQ, Finset.sum_range_succ, if_pos hin]
    have edl : accDL inR y (J + 1) = max (accDL inR y J) (y J) := by simp only [accDL, if_pos hin]
    have ecnt : Nat.count (fun j => inR j = true) (J + 1) = Nat.count (fun j => inR j = true) J + 1 := by
      rw [Nat.count_succ, if_pos hin]
    have e1t : (inR J).toNat = 1 := by rw [hin]; rfl
    rw [e1t]
    set f : ℕ → Fin 24 → ℕ := fun t => sS n d E A J (y J) 0 0 0 0 0 0
      (arr (n + 1) (ownF (L ++ List.replicate t J)) (L ++ List.replicate t J).length) (n + 1)
      (L ++ List.replicate t J).length ((n + 1) ^ (L ++ List.replicate t J).length) 1 (2 ^ J) (accM2 inR y J)
      (accDL inR y J) (accSQ inR y J) (Nat.count (fun j => inR j = true) J) 0 0 with hf
    have rrep := LS.Run.rep (n := ev 5) (s := sApp) (N := y J) (S := 30) (W := Nat.size (VS n))
      (σ := sS n d E A J (y J) 0 0 0 0 0 0 (arr (n + 1) (ownF L) L.length) (n + 1) L.length ((n + 1) ^ L.length) 1
        (2 ^ J) (accM2 inR y J) (accDL inR y J) (accSQ inR y J) (Nat.count (fun j => inR j = true) J) 0 0)
      f (by simp [hf]) (by simp) (fun t ht => by
        have hlt : (L ++ List.replicate t J).length + 1 ≤ n * n + 1 := by
          have : L'.length = L.length + y J := by rw [eL]; simp
          simp only [List.length_append, List.length_replicate]; omega
        have := run_sApp hb (y := y J) (pj := 2 ^ J) (m2 := accM2 inR y J) (dl := accDL inR y J)
          (sq := accSQ inR y J) (mm := Nat.count (fun j => inR j = true) J) (L ++ List.replicate t J) hJ
          (fun x hx => by
            rcases List.mem_append.1 hx with h | h
            · exact fmem x h
            · rw [List.eq_of_mem_replicate h]; exact hJ) hlt
          (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
              rcases hv with h | h | h | h | h | h <;> (subst h; omega))
        refine this.congr_out ?_
        simp only [hf, List.replicate_succ', List.append_assoc])
      (by sftac)
    have hfy : f (y J) = sS n d E A J (y J) 0 0 0 0 0 0 (arr (n + 1) (ownF L') L'.length) (n + 1) L'.length
        ((n + 1) ^ L'.length) 1 (2 ^ J) (accM2 inR y J) (accDL inR y J) (accSQ inR y J)
        (Nat.count (fun j => inR j = true) J) 0 0 := by simp only [hf, eL]
    rw [hfy] at rrep
    have racc := run_sAcc (n := n) (d := d) (E := E) (A := A) (J := J) (y := y J)
      (own := arr (n + 1) (ownF L') L'.length) (m := L'.length) (pw := (n + 1) ^ L'.length) (pj := 2 ^ J)
      (m2 := accM2 inR y J) (dl := accDL inR y J) (sq := accSQ inR y J) (mm := Nat.count (fun j => inR j = true) J)
      (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rw [em2] at g4; rw [esq] at g5; rw [edl] at g6
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (subst h; omega))
    rw [← em2, ← esq, ← edl, ← ecnt] at racc
    refine (LS.Run.ite_pos (by simp) (rrep.seq racc) (by sftac)).mono ?_ le_rfl
    simp only [ev, RM.LE.steps]
    nlinarith
  · have eL : L' = L := by rw [hL', ownL_succ, if_neg hin, List.append_nil]
    have em2 : accM2 inR y (J + 1) = accM2 inR y J := by simp only [accM2, Finset.sum_range_succ, if_neg hin, add_zero]
    have esq : accSQ inR y (J + 1) = accSQ inR y J := by simp only [accSQ, Finset.sum_range_succ, if_neg hin, add_zero]
    have edl : accDL inR y (J + 1) = accDL inR y J := by simp only [accDL, if_neg hin]
    have ecnt : Nat.count (fun j => inR j = true) (J + 1) = Nat.count (fun j => inR j = true) J := by
      rw [Nat.count_succ, if_neg hin, add_zero]
    have e0 : (inR J).toNat = 0 := by simp at hin; rw [hin]; rfl
    rw [eL, em2, esq, edl, ecnt]
    refine (LS.Run.ite_neg (by simp [e0]) LS.Run.skip (by sftac)).mono ?_ le_rfl
    simp only [ev, RM.LE.steps]; omega

/-- The end of a vertex: clear the degree, advance `2^j` and `j`, clear the bit. -/
def sVEnd : LS 24 := .seq (.assign 5 (ec 0)) (.seq (.assign 17 (emul (ev 17) (ec 2))) (.seq (.assign 4 (eadd (ev 4) (ec 1)))
  (.assign 16 (ec 0))))

theorem run_sV4 {n d E A : ℕ} (hb : SBnd n d E A) {J : ℕ} (hJ : J < n) :
    LS.Run sVEnd (sSt3 n d E A J) (sSt n d E A (J + 1)) 30 (Nat.size (VS n)) := by
  have F' := sfacts hb (J := J + 1) hJ
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  have hinr : (sInR E J).toNat ≤ 1 := Bool.toNat_le _
  have hyn : sY n d E A J ≤ n := (sY_le n d E A J).trans hb.hd
  unfold sSt3 sSt
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := F'
  have hpj : 2 ^ J * 2 ≤ VS n := by rw [← pow_succ]; exact g8
  have hpj' : 2 ^ J ≤ VS n := (Nat.pow_le_pow_right (by omega) (by omega)).trans g8
  set inR := sInR E
  set y := sY n d E A
  set L' := ownL inR y (J + 1)
  set M2 := accM2 inR y (J + 1)
  set DL := accDL inR y (J + 1)
  set SQ := accSQ inR y (J + 1)
  set CN := Nat.count (fun j => inR j = true) (J + 1)
  set OW := arr (n + 1) (ownF L') L'.length
  set PW := (n + 1) ^ L'.length
  have a1 := LS.Run.assign 5 (ec 0) (W := Nat.size (VS n))
    (σ := sS n d E A J (y J) 0 0 0 0 0 0 OW (n + 1) L'.length PW (inR J).toNat (2 ^ J) M2 DL SQ CN 0 0) (by sftac)
  simp only [ec_eval, sS_u5] at a1
  have a2 := LS.Run.assign 17 (emul (ev 17) (ec 2)) (W := Nat.size (VS n))
    (σ := sS n d E A J 0 0 0 0 0 0 0 OW (n + 1) L'.length PW (inR J).toNat (2 ^ J) M2 DL SQ CN 0 0) (by sftac)
  simp only [emul_eval, ev_eval, ec_eval, sS_17, sS_u17] at a2
  have a3 := LS.Run.assign 4 (eadd (ev 4) (ec 1)) (W := Nat.size (VS n))
    (σ := sS n d E A J 0 0 0 0 0 0 0 OW (n + 1) L'.length PW (inR J).toNat (2 ^ J * 2) M2 DL SQ CN 0 0) (by sftac)
  simp only [eadd_eval, ev_eval, ec_eval, sS_4, sS_u4] at a3
  have a4 := LS.Run.assign 16 (ec 0) (W := Nat.size (VS n))
    (σ := sS n d E A (J + 1) 0 0 0 0 0 0 0 OW (n + 1) L'.length PW (inR J).toNat (2 ^ J * 2) M2 DL SQ CN 0 0)
    (by sftac)
  simp only [ec_eval, sS_u16] at a4
  refine ((a1.seq (a2.seq (a3.seq a4))).congr_out ?_).mono ?_ le_rfl
  · rw [← pow_succ]
  · simp [emul, eadd, ev, ec, RM.LE.steps]

/-- **One vertex, as a run.** -/
theorem run_sVert {n d E A : ℕ} (hb : SBnd n d E A) {J : ℕ} (hJ : J < n) :
    LS.Run sVert (sSt n d E A J) (sSt n d E A (J + 1)) (200 * (n + 1)) (Nat.size (VS n)) :=
  ((run_sV1 hb hJ).seq ((run_sV2 hb hJ).seq ((run_sV3 hb hJ).seq (run_sV4 hb hJ)))).mono (by omega) le_rfl

/-! ### The whole setup -/

def sInit : LS 24 := .seq (.assign 13 (eadd (ev 0) (ec 1))) (.seq (.assign 15 (ec 1)) (.assign 17 (ec 1)))

/-- `t₁ += [t₂ ≤ m]; t₂ := 2 t₂` (the log loop). -/
def sLog : LS 24 := .seq (.assign 22 (eadd (ev 22) (ele (ev 23) (ev 21)))) (.assign 23 (emul (ec 2) (ev 23)))

/-- The cap `J = (M₂² + M² − 1) / M² + ⌊log₂ m⌋ + 1`. -/
def sCap : LS 24 :=
  .assign 22 (eadd (eadd (ediv (esub (eadd (emul (ev 18) (ev 18)) (emul (ev 14) (ev 14))) (ec 1))
    (emul (ev 14) (ev 14))) (ev 22)) (ec 1))

def sFin : LS 24 :=
  .seq (.assign 15 (ec 0)) (.seq (.assign 17 (ec 0)) (.seq (.assign 4 (ec 0)) (.seq (.assign 23 (ec 2))
    (.seq (.rep (ev 21) sLog) (.seq (.assign 23 (ec 0)) sCap)))))

/-- **The setup program.** -/
def setupL : LS 24 := .seq sInit (.seq (.rep (ev 0) sVert) sFin)

/-- The cap from the sums. -/
def capOf (M2 M mm : ℕ) : ℕ := (M2 * M2 + M * M - 1) / (M * M) + Nat.log 2 mm + 1

/-- The setup's output. -/
def sOut (n d E A : ℕ) : Fin 24 → ℕ :=
  sS n d E A 0 0 0 0 0 0 0 0 (arr (n + 1) (ownF (ownL (sInR E) (sY n d E A) n)) (ownL (sInR E) (sY n d E A) n).length)
    (n + 1) (ownL (sInR E) (sY n d E A) n).length 0 0 0 (accM2 (sInR E) (sY n d E A) n)
    (accDL (sInR E) (sY n d E A) n) (accSQ (sInR E) (sY n d E A) n) (Nat.count (fun j => sInR E j = true) n)
    (capOf (accM2 (sInR E) (sY n d E A) n) (ownL (sInR E) (sY n d E A) n).length
      (Nat.count (fun j => sInR E j = true) n)) 0

theorem iter_sLog_val (mm : ℕ) : ∀ k, lgc mm k + (decide (2 ^ (k + 1) ≤ mm)).toNat = lgc mm (k + 1) := by
  intro k; rw [lgc, lgc, Finset.sum_range_succ]

theorem capOf_le {n M2 M mm : ℕ} (hM2 : M2 ≤ (n + 1) ^ 5) (hmm : mm ≤ n) : capOf M2 M mm ≤ (n + 1) ^ 10 + n + 2 := by
  unfold capOf
  have h1 : (M2 * M2 + M * M - 1) / (M * M) ≤ M2 * M2 + 1 := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp
    · calc (M2 * M2 + M * M - 1) / (M * M) ≤ (M2 * M2 + M * M) / (M * M) := Nat.div_le_div_right (by omega)
        _ = M2 * M2 / (M * M) + 1 := by rw [Nat.add_div_right _ (by positivity)]
        _ ≤ M2 * M2 + 1 := by have := Nat.div_le_self (M2 * M2) (M * M); omega
  have h2 : Nat.log 2 mm ≤ n := (Nat.log_le_self 2 mm).trans hmm
  have h3 : M2 * M2 ≤ (n + 1) ^ 10 := by
    calc M2 * M2 ≤ (n + 1) ^ 5 * (n + 1) ^ 5 := Nat.mul_le_mul hM2 hM2
      _ = (n + 1) ^ 10 := by ring
  omega

theorem run_sInit {n d E A : ℕ} (hb : SBnd n d E A) :
    LS.Run sInit (sS n d E A 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (sSt n d E A 0) 15 (Nat.size (VS n)) := by
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  have h1 : (1 : ℕ) ≤ VS n := Nat.one_le_two_pow
  have a1 := LS.Run.assign 13 (eadd (ev 0) (ec 1)) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (by sftac)
  simp only [eadd_eval, ev_eval, ec_eval, sS_0, sS_u13] at a1
  have a2 := LS.Run.assign 15 (ec 1) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 0 (n + 1) 0 0 0 0 0 0 0 0 0 0) (by sftac)
  simp only [ec_eval, sS_u15] at a2
  have a3 := LS.Run.assign 17 (ec 1) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 0 (n + 1) 0 1 0 0 0 0 0 0 0 0) (by sftac)
  simp only [ec_eval, sS_u17] at a3
  refine ((a1.seq (a2.seq a3)).congr_out ?_).mono ?_ le_rfl
  · simp [sSt, ownL, arr, accM2, accSQ, accDL]
  · simp [eadd, ev, ec, RM.LE.steps]

theorem run_sLoop {n d E A : ℕ} (hb : SBnd n d E A) :
    LS.Run (.rep (ev 0) sVert) (sSt n d E A 0) (sSt n d E A n) (3 + n * (200 * (n + 1) + 6)) (Nat.size (VS n)) := by
  have F := sfacts hb (J := 0) (by omega)
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -, -⟩ := F
  have hσ : msz (sSt n d E A 0) ≤ Nat.size (VS n) := by unfold sSt; sftac
  exact LS.Run.rep (sSt n d E A) rfl (by simp [sSt]) (fun J hJ => run_sVert hb hJ) hσ

theorem capOf_le_VS {n M2 M mm : ℕ} (hM2 : M2 ≤ (n + 1) ^ 5) (hmm : mm ≤ n) : capOf M2 M mm ≤ VS n := by
  refine (capOf_le hM2 hmm).trans (le_VS (k := 10 * n + 2) ?_ (by nlinarith [cube_ge n]))
  have h1 := n1_pow_le n 10
  have h2 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (n * 10) ≤ 2 ^ (10 * n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (n + 1) ≤ 2 ^ (10 * n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 ^ (10 * n + 2) = 2 ^ (10 * n + 1) + 2 ^ (10 * n + 1) := by rw [pow_succ]; ring
  omega

set_option maxHeartbeats 1000000 in
theorem run_sFin {n d E A : ℕ} (hb : SBnd n d E A) :
    LS.Run sFin (sSt n d E A n) (sOut n d E A) (60 + 30 * n) (Nat.size (VS n)) := by
  have F := sfacts hb (J := n) le_rfl
  have := hb.n1_le; have := hb.E_le; have := hb.A_le; have := hb.hd
  have h1 : (1 : ℕ) ≤ VS n := Nat.one_le_two_pow
  have h2V : 2 ≤ VS n := le_VS (k := 1) (by norm_num) (by nlinarith [cube_ge n])
  unfold sSt sOut
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -, -⟩ := F
  set inR := sInR E
  set y := sY n d E A
  set L := ownL inR y n
  set M2 := accM2 inR y n
  set DL := accDL inR y n
  set SQ := accSQ inR y n
  set MM := Nat.count (fun j => inR j = true) n
  set OW := arr (n + 1) (ownF L) L.length
  set PW := (n + 1) ^ L.length
  have hpwV : ∀ k ≤ n, 2 ^ (k + 1) ≤ VS n := fun k hk =>
    le_VS (Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ k + 1)) (by nlinarith [cube_ge n])
  have a1 := LS.Run.assign 15 (ec 0) (W := Nat.size (VS n))
    (σ := sS n d E A n 0 0 0 0 0 0 0 OW (n + 1) L.length PW 0 (2 ^ n) M2 DL SQ MM 0 0) (by sftac)
  simp only [ec_eval, sS_u15] at a1
  have a2 := LS.Run.assign 17 (ec 0) (W := Nat.size (VS n))
    (σ := sS n d E A n 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 (2 ^ n) M2 DL SQ MM 0 0) (by sftac)
  simp only [ec_eval, sS_u17] at a2
  have a3 := LS.Run.assign 4 (ec 0) (W := Nat.size (VS n))
    (σ := sS n d E A n 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM 0 0) (by sftac)
  simp only [ec_eval, sS_u4] at a3
  have a4 := LS.Run.assign 23 (ec 2) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM 0 0) (by sftac)
  simp only [ec_eval, sS_u23] at a4
  have a5 := LS.Run.rep (n := ev 21) (s := sLog) (N := MM) (S := 20) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM 0 2)
    (fun k => sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM (lgc MM k) (2 ^ (k + 1)))
    (by simp [lgc]) (by simp) (fun k hk => by
      have hl : lgc MM k ≤ k := by
        unfold lgc; calc _ ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum fun i _ => Bool.toNat_le _
          _ = k := by simp
      have hp := hpwV k (by omega)
      have hp' := hpwV (k + 1) (by omega)
      have b1 := LS.Run.assign 22 (eadd (ev 22) (ele (ev 23) (ev 21))) (W := Nat.size (VS n))
        (σ := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM (lgc MM k) (2 ^ (k + 1))) (by sftac)
      simp only [eadd_eval, ele_eval, ev_eval, sS_22, sS_23, sS_21, sS_u22] at b1
      replace b1 := b1.congr_out (σ'' := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM
        (lgc MM (k + 1)) (2 ^ (k + 1))) (by congr; exact iter_sLog_val MM k)
      have hl' : lgc MM (k + 1) ≤ k + 1 := by rw [← iter_sLog_val]; have := Bool.toNat_le (decide (2 ^ (k + 1) ≤ MM)); omega
      have b2 := LS.Run.assign 23 (emul (ec 2) (ev 23)) (W := Nat.size (VS n))
        (σ := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM (lgc MM (k + 1)) (2 ^ (k + 1)))
        (by sftac)
      simp only [emul_eval, ev_eval, ec_eval, sS_23, sS_u23] at b2
      refine ((b1.seq b2).congr_out (by rw [show 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by ring])).mono ?_ le_rfl
      simp [eadd, ele, elt, emul, ev, ec, RM.LE.steps])
    (by sftac)
  have hlog : lgc MM MM = Nat.log 2 MM := lgc_eq_log MM
  rw [hlog] at a5
  have hlogn : Nat.log 2 MM ≤ n := (Nat.log_le_self 2 MM).trans f7
  have hp := hpwV MM f7
  have a6 := LS.Run.assign 23 (ec 0) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM (Nat.log 2 MM) (2 ^ (MM + 1))) (by sftac)
  simp only [ec_eval, sS_u23] at a6
  have a7 := LS.Run.assign 22 (eadd (eadd (ediv (esub (eadd (emul (ev 18) (ev 18)) (emul (ev 14) (ev 14))) (ec 1))
      (emul (ev 14) (ev 14))) (ev 22)) (ec 1)) (W := Nat.size (VS n))
    (σ := sS n d E A 0 0 0 0 0 0 0 0 OW (n + 1) L.length 0 0 0 M2 DL SQ MM (Nat.log 2 MM) 0) (by sftac)
  simp only [eadd_eval, ediv_eval, esub_eval, emul_eval, ev_eval, ec_eval, sS_18, sS_14, sS_22, sS_u22] at a7
  refine ((a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq a7)))))).congr_out ?_).mono ?_ le_rfl
  · simp only [capOf]
  · simp only [ev, ec, eadd, ediv, esub, emul, RM.LE.steps]
    omega

/-- **The setup, as a run.** -/
theorem run_setupL {n d E A : ℕ} (hb : SBnd n d E A) :
    LS.Run setupL (sS n d E A 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (sOut n d E A)
      (300 * (n + 1) * (n + 1)) (Nat.size (VS n)) :=
  ((run_sInit hb).seq ((run_sLoop hb).seq (run_sFin hb))).mono (by nlinarith) le_rfl

end

end FullParams

end RegularSampling
