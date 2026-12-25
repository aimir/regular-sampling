/-
  M5, switching samplers: re-pairing on the machine. `repCore` copies the pairing array into `px` and re-pairs four
  pairs by eight array writes: `z₁z₅, z₃z₇, y₁y₅, y₃y₇` (the `yᵢ` the old partners). On an array `arr (m + 1) f m` the
  result is `arr (m + 1) (repF f z₁ z₃ z₅ z₇) m`.
-/
import RegularSampling.Full.FBStepPred

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- The re-paired entries: `z₁z₅, z₃z₇` and the old partners `f z₁ f z₅, f z₃ f z₇`. -/
def repF (f : ℕ → ℕ) (a b c d : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update f a c) c a) b d) d b) (f a) (f c)) (f c) (f a)) (f b) (f d)) (f d) (f b)

theorem upd_lt {f : ℕ → ℕ} {L B : ℕ} (hf : ∀ s < L, f s < B) (t : ℕ) {v : ℕ} (hv : v < B) :
    ∀ s < L, Function.update f t v s < B := by
  intro s hs
  by_cases h : s = t
  · subst h; simpa using hv
  · rw [Function.update_of_ne h]; exact hf s hs

theorem twice_pow_le_VU (m nv : ℕ) : 2 * (m + 1) ^ m ≤ VU m nv := by
  unfold VU
  calc 2 * (m + 1) ^ m ≤ (m + nv + 8) ^ 8 * (m + nv + 8) ^ m := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) _)
        calc 2 ≤ 8 ^ 8 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    _ = (m + nv + 8) ^ (8 + m) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem L_ne_X (i : Fin 26) (j : Fin 44) : L i ≠ X j := by
  intro e
  have := congrArg Fin.val e
  simp only [L, X, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- **One array write into `px`.** -/
theorem run_setPX {m pa ow nv : ℕ} (g : ℕ → ℕ) (hg : ∀ s < m, g s < m + 1) (jt jv : Fin 44) (x : Fin 44 → ℕ)
    (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hx : msz x ≤ Nat.size (VU m nv)) (hpx : x 22 = arr (m + 1) g m)
    (ht : x jt < m) (hv : x jv < m + 1) :
    LS.Run (setL (X 22) (L 1) (X jt) (X jv) (L 24))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x)
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
        (Function.update x 22 (arr (m + 1) (Function.update g (x jt) (x jv)) m))) (12 * m + 40)
      (Nat.size (VU m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hW1 := one_le_size_VU m nv
  have h2 := twice_pow_le_VU m nv
  have hpow : (m + 1) ^ x jt ≤ (m + 1) ^ m := Nat.pow_le_pow_right (by omega) ht.le
  have hpow1 : (m + 1) ^ (x jt + 1) ≤ (m + 1) ^ m := Nat.pow_le_pow_right (by omega) ht
  have harr := arr_le hg (by omega : 1 ≤ m + 1)
  have hvp : x jv * (m + 1) ^ x jt < (m + 1) ^ m := by
    calc x jv * (m + 1) ^ x jt < (m + 1) * (m + 1) ^ x jt :=
          Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by omega))
      _ = (m + 1) ^ (x jt + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := hpow1
  have h := LS.Run.setL (a := NU) (X 22) (L 1) (X jt) (X jv) (L 24) (by decide) (L_ne_X 24 jt) (by decide) (L_ne_X 24 jv)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x) (by usimp)
    (W := Nat.size (VU m nv)) (msz_uS_of (by ttac) hx) hW1
    (by usimp; exact Nat.size_le_size (by omega))
    (by usimp; rw [hpx]; exact Nat.size_le_size (by omega))
  refine (h.congr_out ?_).mono (by usimp; omega) le_rfl
  usimp
  rw [hpx, arr_get hg ht, arr_set hg ht]

/-- `px :=` the pairing array with `z₁z₅, z₃z₇, y₁y₅, y₃y₇` re-paired. -/
def repCore : LS NU :=
  .seq (.assign (X 22) (ev (L 2))) (.seq ((setL (X 22) (L 1) (X 5) (X 7) (L 24))) (.seq ((setL (X 22) (L 1) (X 7) (X 5) (L 24))) (.seq ((setL (X 22) (L 1) (X 6) (X 8) (L 24))) (.seq ((setL (X 22) (L 1) (X 8) (X 6) (L 24))) (.seq ((setL (X 22) (L 1) (X 9) (X 11) (L 24))) (.seq ((setL (X 22) (L 1) (X 11) (X 9) (L 24))) (.seq ((setL (X 22) (L 1) (X 10) (X 12) (L 24))) ((setL (X 22) (L 1) (X 12) (X 10) (L 24))))))))))

set_option maxHeartbeats 1000000 in
theorem run_repCore {m ow nv : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (x : Fin 44 → ℕ)
    (hpa : arr (m + 1) f m ≤ VT m nv) (how : ow ≤ VT m nv) (hx : msz x ≤ Nat.size (VU m nv)) (hz1 : x 5 < m)
    (hz3 : x 6 < m) (hz5 : x 7 < m) (hz7 : x 8 < m) (hy1 : x 9 = f (x 5)) (hy3 : x 10 = f (x 6))
    (hy5 : x 11 = f (x 7)) (hy7 : x 12 = f (x 8)) :
    LS.Run repCore (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x)
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (repF f (x 5) (x 6) (x 7) (x 8)) m)))
      (8 * (12 * m + 40) + 10) (Nat.size (VU m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hVV := VT_le_VU m nv
  have h2 := twice_pow_le_VU m nv
  have hszA : ∀ g : ℕ → ℕ, (∀ s < m, g s < m + 1) → Nat.size (arr (m + 1) g m) ≤ Nat.size (VU m nv) := by
    intro g hg; exact Nat.size_le_size (by have := arr_le hg (by omega : 1 ≤ m + 1); omega)
  have hxA : ∀ g : ℕ → ℕ, (∀ s < m, g s < m + 1) → msz (Function.update x 22 (arr (m + 1) g m)) ≤ Nat.size (VU m nv) :=
    fun g hg => RM.msz_update_le' hx 22 (hszA g hg)
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hy1' : f (x 5) < m := hf _ hz1
  have hy3' : f (x 6) < m := hf _ hz3
  have hy5' : f (x 7) < m := hf _ hz5
  have hy7' : f (x 8) < m := hf _ hz7
  have a0 := LS.Run.assign (a := NU) (X 22) (ev (L 2)) (W := Nat.size (VU m nv)) (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x)
    (msz_uS_of (by ttac) hx)
  usimp at a0
  have hg0 : ∀ s < m, (f) s < m + 1 := hf1
  have a1 := (run_setPX (pa := arr (m + 1) f m) (f) hg0 5 7 (Function.update x 22 (arr (m + 1) (f) m)) hpa how
    (hxA _ hg0) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update f (x 5) (x 7)) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg1 : ∀ s < m, (Function.update f (x 5) (x 7)) s < m + 1 := upd_lt hg0 _ (by omega)
  have a2 := (run_setPX (pa := arr (m + 1) f m) (Function.update f (x 5) (x 7)) hg1 7 5 (Function.update x 22 (arr (m + 1) (Function.update f (x 5) (x 7)) m)) hpa how
    (hxA _ hg1) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg2 : ∀ s < m, (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) s < m + 1 := upd_lt hg1 _ (by omega)
  have a3 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) hg2 6 8 (Function.update x 22 (arr (m + 1) (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) m)) hpa how
    (hxA _ hg2) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg3 : ∀ s < m, (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) s < m + 1 := upd_lt hg2 _ (by omega)
  have a4 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) hg3 8 6 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) m)) hpa how
    (hxA _ hg3) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg4 : ∀ s < m, (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) s < m + 1 := upd_lt hg3 _ (by omega)
  have a5 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) hg4 9 11 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) m)) hpa how
    (hxA _ hg4) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg5 : ∀ s < m, (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) s < m + 1 := upd_lt hg4 _ (by omega)
  have a6 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) hg5 11 9 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) m)) hpa how
    (hxA _ hg5) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg6 : ∀ s < m, (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) s < m + 1 := upd_lt hg5 _ (by omega)
  have a7 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) hg6 10 12 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) m)) hpa how
    (hxA _ hg6) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) (f (x 6)) (f (x 8))) m)))
    (by simp [hy1, hy3, hy5, hy7])
  have hg7 : ∀ s < m, (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) (f (x 6)) (f (x 8))) s < m + 1 := upd_lt hg6 _ (by omega)
  have a8 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) (f (x 6)) (f (x 8))) hg7 12 10 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) (f (x 6)) (f (x 8))) m)) hpa how
    (hxA _ hg7) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update f (x 5) (x 7)) (x 7) (x 5)) (x 6) (x 8)) (x 8) (x 6)) (f (x 5)) (f (x 7))) (f (x 7)) (f (x 5))) (f (x 6)) (f (x 8))) (f (x 8)) (f (x 6))) m)))
    (by simp [hy1, hy3, hy5, hy7])
  refine (a0.seq (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq a8)))))))).congr_out ?_ |>.mono ?_ le_rfl
  · rfl
  · simp only [ev, RM.LE.steps]; omega

end

end FullParams

end RegularSampling
