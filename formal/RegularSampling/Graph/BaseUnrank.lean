/-
  Lemma BASE, unranking step by step (the machine's view).

  `uSt t` is the state after `t` unranking steps from degrees `y0` and rank `r0` on `m` vertices: the degrees of the
  remaining `m − t` vertices and the remaining rank; `uSel t` is the mask chosen at step `t`, and `uH t` the edges
  written so far. The edges written plus the edges of the rest's unranking are the edges of the whole unranking
  (`uH_add`); at the end the written edges are the whole graph's (`uH_final`). The remaining rank stays below the
  remaining count (`uSt_valid`), so every step finds its mask.
-/
import RegularSampling.Graph.BaseDecode

namespace RegularSampling

namespace BaseCount

open Finset

variable (m : ℕ) (y0 : ℕ → ℕ) (r0 : ℕ)

/-- The unranking state after `t` steps: the remaining degrees and rank. -/
def uSt : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (y0, r0)
  | t + 1 =>
    let s := uSt t
    let p := pick (List.range (2 ^ (m - t - 1))) (wtN (m - t - 1) s.1) s.2
    (decN s.1 p.1, p.2)

/-- The mask chosen at step `t`. -/
def uSel (t : ℕ) : ℕ := (pick (List.range (2 ^ (m - t - 1))) (wtN (m - t - 1) (uSt m y0 r0 t).1) (uSt m y0 r0 t).2).1

/-- The edges written in the first `t` steps. -/
def uH (P : ℕ → ℕ) (n t : ℕ) : ℕ := ∑ s ∈ range t, edgesN P n s (m - s - 1) (uSel m y0 r0 s)

theorem uSt_succ (t : ℕ) : uSt m y0 r0 (t + 1) =
    (decN (uSt m y0 r0 t).1 (uSel m y0 r0 t),
      (pick (List.range (2 ^ (m - t - 1))) (wtN (m - t - 1) (uSt m y0 r0 t).1) (uSt m y0 r0 t).2).2) := rfl

theorem uH_succ (P : ℕ → ℕ) (n t : ℕ) :
    uH m y0 r0 P n (t + 1) = uH m y0 r0 P n t + edgesN P n t (m - t - 1) (uSel m y0 r0 t) := by
  unfold uH; rw [Finset.sum_range_succ]

theorem uH_zero (P : ℕ → ℕ) (n : ℕ) : uH m y0 r0 P n 0 = 0 := by simp [uH]

/-- **The unranking invariant.** -/
theorem uH_add (P : ℕ → ℕ) (n : ℕ) : ∀ t ≤ m,
    uH m y0 r0 P n t + encOff P n t (unrank (m - t) (fun i => (uSt m y0 r0 t).1 i) (uSt m y0 r0 t).2) =
      encOff P n 0 (unrank m (fun i => y0 i) r0)
  | 0, _ => by rw [uH_zero, zero_add]; rfl
  | t + 1, ht => by
    have ih := uH_add P n t (by omega)
    obtain ⟨k, hk⟩ : ∃ k, m - t = k + 1 := ⟨m - t - 1, by omega⟩
    have hk' : m - (t + 1) = k := by omega
    have hk'' : m - t - 1 = k := by omega
    rw [hk, unrankN_succ, encOff_ext, ← add_assoc] at ih
    rw [← ih, uH_succ, hk', uSt_succ]
    unfold uSel
    rw [hk'']

theorem uH_final (P : ℕ → ℕ) (n : ℕ) : uH m y0 r0 P n m = encOff P n 0 (unrank m (fun i => y0 i) r0) := by
  have := uH_add m y0 r0 P n m le_rfl
  rw [Nat.sub_self, encOff_zero, add_zero] at this
  exact this

/-- **The remaining rank stays below the remaining count.** -/
theorem uSt_valid (h : r0 < gcN m y0) : ∀ t ≤ m, (uSt m y0 r0 t).2 < gcN (m - t) (uSt m y0 r0 t).1
  | 0, _ => h
  | t + 1, ht => by
    have ih := uSt_valid h t (by omega)
    obtain ⟨k, hk⟩ : ∃ k, m - t = k + 1 := ⟨m - t - 1, by omega⟩
    have hk' : m - (t + 1) = k := by omega
    have hk'' : m - t - 1 = k := by omega
    rw [hk] at ih
    rw [hk', uSt_succ]
    unfold uSel
    rw [hk'']
    exact pick_validN ih

theorem uSt_lt {V : ℕ} (hy : ∀ i, y0 i < V) : ∀ t i, (uSt m y0 r0 t).1 i < V
  | 0, i => hy i
  | t + 1, i => by
    rw [uSt_succ]
    show decN (uSt m y0 r0 t).1 (uSel m y0 r0 t) i < V
    have := uSt_lt hy t (i + 1)
    unfold decN; omega

theorem uSt_zero_beyond (hy : ∀ i, m ≤ i → y0 i = 0) : ∀ t i, m - t ≤ i → (uSt m y0 r0 t).1 i = 0
  | 0, i, hi => hy i (by omega)
  | t + 1, i, hi => by
    rw [uSt_succ]
    show decN (uSt m y0 r0 t).1 (uSel m y0 r0 t) i = 0
    by_cases ht : t < m
    · have := uSt_zero_beyond hy t (i + 1) (by omega)
      unfold decN; omega
    · have := uSt_zero_beyond hy t (i + 1) (by omega)
      unfold decN; omega

/-! ### The pick scan, step by step -/

theorem pickSt_fst_le (w : ℕ → ℕ) (r q : ℕ) : (pickSt w r q).1 ≤ 1 := by
  unfold pickSt; split_ifs <;> simp

theorem pickSt_sel_zero (w : ℕ → ℕ) (r q : ℕ) (h : (pickSt w r q).1 = 0) : (pickSt w r q).2.1 = 0 := by
  unfold pickSt at h ⊢; split_ifs at h ⊢ <;> simp_all

/-- The scan's step in arithmetic form: found flag. -/
theorem pickSt_fst_succ (w : ℕ → ℕ) (r q : ℕ) : (pickSt w r (q + 1)).1 =
    (pickSt w r q).1 + (decide ((pickSt w r q).1 = 0)).toNat * (decide ((pickSt w r q).2.2 < w q)).toNat := by
  rw [pickSt_succ]
  have h1 := pickSt_fst_le w r q
  unfold pickStep
  by_cases h0 : (pickSt w r q).1 = 0
  · rw [if_pos h0, h0]
    by_cases h2 : (pickSt w r q).2.2 < w q
    · rw [if_pos h2]; simp [h2]
    · rw [if_neg h2]; simp [h2]
  · rw [if_neg h0]; simp [h0]

/-- The scan's step in arithmetic form: selected mask. -/
theorem pickSt_sel_succ (w : ℕ → ℕ) (r q : ℕ) : (pickSt w r (q + 1)).2.1 =
    (pickSt w r q).2.1 + (decide ((pickSt w r q).1 = 0)).toNat * (decide ((pickSt w r q).2.2 < w q)).toNat * q := by
  rw [pickSt_succ]
  unfold pickStep
  by_cases h0 : (pickSt w r q).1 = 0
  · have hs := pickSt_sel_zero w r q h0
    rw [if_pos h0]
    by_cases h2 : (pickSt w r q).2.2 < w q
    · rw [if_pos h2]; simp [h0, h2, hs]
    · rw [if_neg h2]; simp [h0, h2]
  · rw [if_neg h0]; simp [h0]

/-- The scan's step in arithmetic form: remaining rank. -/
theorem pickSt_rk_succ (w : ℕ → ℕ) (r q : ℕ) : (pickSt w r (q + 1)).2.2 =
    (pickSt w r q).2.2 - (decide ((pickSt w r q).1 = 0)).toNat * (1 - (decide ((pickSt w r q).2.2 < w q)).toNat) * w q := by
  rw [pickSt_succ]
  unfold pickStep
  by_cases h0 : (pickSt w r q).1 = 0
  · rw [if_pos h0]
    by_cases h2 : (pickSt w r q).2.2 < w q
    · rw [if_pos h2]; simp [h0, h2]
    · rw [if_neg h2]; simp [h0, h2]
  · rw [if_neg h0]; simp [h0]

theorem pick_snd_le (w : ℕ → ℕ) : ∀ (l : List ℕ) (r : ℕ), (pick l w r).2 ≤ r
  | [], r => le_rfl
  | a :: l, r => by
    unfold pick
    split_ifs
    · exact le_rfl
    · exact (pick_snd_le w l _).trans (Nat.sub_le _ _)

theorem pickSt_rk_le (w : ℕ → ℕ) (r q : ℕ) : (pickSt w r q).2.2 ≤ r := by
  unfold pickSt
  split_ifs
  · exact pick_snd_le w _ r
  · exact Nat.sub_le _ _

theorem uSt_rk_le : ∀ t, (uSt m y0 r0 t).2 ≤ r0
  | 0 => le_rfl
  | t + 1 => by rw [uSt_succ]; exact (pick_snd_le _ _ _).trans (uSt_rk_le t)

end BaseCount

end RegularSampling
