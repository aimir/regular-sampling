/-
  Lemma BASE on the machine: the unranking.

  With the table of counts complete, step `u` of the unranking scans the masks of the remaining degrees, picks the
  first mask whose cumulative weight passes the remaining rank (`unMask`, the scan `pickSt`), replaces the degrees by
  the chosen child and writes the edges between position `u` and the chosen positions (`edgeBody`). After `m` steps
  the edge register holds the encoding of the unranked graph (`uH_final`).
-/
import RegularSampling.Full.BaseDP
import RegularSampling.Graph.BaseUnrank

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseCount

noncomputable section

/-! ### Reading the table during the unranking -/

theorem dg_arr {B L : ℕ} {f : ℕ → ℕ} (hf : ∀ t, f t < B) (l : ℕ) : dg B (arr B f L) l = if l < L then f l else 0 := by
  have hB : 1 ≤ B := by have := hf 0; omega
  split_ifs with hl
  · exact arr_get (fun t _ => hf t) hl
  · unfold dg
    rw [Nat.div_eq_of_lt ((arr_le (fun t _ => hf t) hB).trans_le (Nat.pow_le_pow_right hB (by omega)))]; rfl

/-- **A mask's weight read in a complete table** is its weight in the recursion. -/
theorem wM_eqX {B km kk BT q4 T X : ℕ} {w : ℕ → ℕ} (hB : 1 ≤ B) (hkmB : km ≤ B)
    (hdg : ∀ l, dg B X l = w l) (hw : ∀ l, w l < km) (hkk : kk + 1 ≤ km) (hq4 : q4 = 4 ^ km)
    (hTab : ∀ c', c' < q4 → dlen km c' ≤ km → T / BT ^ c' % BT = BaseCount.tval km c') (mask : ℕ) :
    wM B km kk X T BT mask = wtN kk w mask := by
  have hZ : ∀ l < kk, dg B (arr B (BaseCount.decN (dg B X) mask) kk) l = BaseCount.decN w mask l := by
    intro l hl
    have h1 : dg B (arr B (BaseCount.decN (dg B X) mask) kk) l = BaseCount.decN (dg B X) mask l :=
      arr_get (fun t _ => decN_dg_lt hB _ _ _) hl
    rw [h1]
    unfold BaseCount.decN
    rw [hdg]
  have hvals : ∀ i : Fin kk, BaseCount.decN w mask i < km := decN_lt (fun i _ => hw i) mask
  have hcc : ccM B km kk X mask = BaseCount.code km (hist (fun i : Fin kk => BaseCount.decN w mask i)) := by
    unfold ccM
    congr 1
    funext u
    unfold hcnt
    rw [hist_eq_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [hZ l (Finset.mem_range.1 hl)]
  have hlen : dlen km (ccM B km kk X mask) = kk := by
    rw [hcc]
    unfold dlen decLen
    rw [decList_canon km _ (by rw [tot_hist _ hvals]; omega), length_canonList, tot_hist _ hvals]
  have hlt : ccM B km kk X mask < q4 := hq4 ▸ ccM_lt (by omega)
  have hget : T / BT ^ ccM B km kk X mask % BT = BaseCount.tval km (ccM B km kk X mask) :=
    hTab _ hlt (by omega)
  rw [wtN_eq_wtT (fun i _ => hw i) (by omega)]
  unfold wM wtT
  rw [hget]
  have hiff := vdF_ne_zero_iff B X kk mask
  simp only [hdg] at hiff
  by_cases hok : pc kk mask = w 0 ∧ ∀ i < kk, mask / 2 ^ i % 2 = 1 → 1 ≤ w (i + 1)
  · rw [if_pos hok]
    have hv : vdF B X kk mask = 1 := by
      have h1 := hiff.2 hok
      have h2 := vdF_le B X kk mask
      omega
    rw [hv, one_mul, hcc]
  · rw [if_neg hok]
    have hv : vdF B X kk mask = 0 := by
      by_contra h; exact hok (hiff.1 h)
    rw [hv, zero_mul]

theorem pickSt_sel_le (w : ℕ → ℕ) (r q : ℕ) : (pickSt w r q).2.1 ≤ q := by
  unfold pickSt
  split_ifs with h
  · have := (pick_spec _ _ _ h).1
    exact (List.mem_range.1 this).le
  · exact Nat.zero_le _

/-! ### The unranking registers -/

/-- The remaining degrees after `t` steps, packed. -/
def unY (B km : ℕ) (y0 : ℕ → ℕ) (r0 t : ℕ) : ℕ := arr B (uSt km y0 r0 t).1 (km - t)

/-- The remaining positions after `t` steps, packed. -/
def unP (B km : ℕ) (P' : ℕ → ℕ) (t : ℕ) : ℕ := arr B (fun l => P' (t + l)) (km - t)

/-- The edges between position `t` and the mask's positions below `t + 1 + i`. -/
def eAcc (P' : ℕ → ℕ) (n t S i : ℕ) : ℕ :=
  ∑ l ∈ Finset.range i, S / 2 ^ l % 2 * (2 ^ (P' t * n + P' (t + 1 + l)) + 2 ^ (P' (t + 1 + l) * n + P' t))

theorem eAcc_succ' (H0 : ℕ) (P' : ℕ → ℕ) (n t S i : ℕ) : H0 + eAcc P' n t S (i + 1) =
    H0 + eAcc P' n t S i + S / 2 ^ i % 2 * (2 ^ (P' t * n + P' (t + 1 + i)) + 2 ^ (P' (t + 1 + i) * n + P' t)) := by
  unfold eAcc; rw [Finset.sum_range_succ, ← add_assoc]

theorem eAcc_zero (P' : ℕ → ℕ) (n t S : ℕ) : eAcc P' n t S 0 = 0 := by simp [eAcc]

theorem eAcc_full (P' : ℕ → ℕ) (n t S kk : ℕ) : eAcc P' n t S kk = edgesN P' n t kk S := rfl

theorem eAcc_le {P' : ℕ → ℕ} {n : ℕ} (hP : ∀ l, P' l < n) (t S i : ℕ) : eAcc P' n t S i ≤ i * 2 ^ (n * n + 1) := by
  unfold eAcc
  calc _ ≤ ∑ _l ∈ Finset.range i, 2 ^ (n * n + 1) := Finset.sum_le_sum fun l _ => by
          have hb := bit_le_one S l
          have h1 : P' t * n + P' (t + 1 + l) < n * n := by
            have := hP t; have := hP (t + 1 + l); nlinarith
          have h2 : P' (t + 1 + l) * n + P' t < n * n := by
            have := hP t; have := hP (t + 1 + l); nlinarith
          have h3 : 2 ^ (P' t * n + P' (t + 1 + l)) ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) h1.le
          have h4 : 2 ^ (P' (t + 1 + l) * n + P' t) ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) h2.le
          rw [pow_succ]
          calc S / 2 ^ l % 2 * (2 ^ (P' t * n + P' (t + 1 + l)) + 2 ^ (P' (t + 1 + l) * n + P' t))
              ≤ 1 * (2 ^ (n * n) + 2 ^ (n * n)) := Nat.mul_le_mul hb (Nat.add_le_add h3 h4)
            _ = 2 ^ (n * n) * 2 := by ring
    _ = i * 2 ^ (n * n + 1) := by simp

theorem edgesN_le {P' : ℕ → ℕ} {n : ℕ} (hP : ∀ l, P' l < n) (t kk S : ℕ) : edgesN P' n t kk S ≤ kk * 2 ^ (n * n + 1) :=
  eAcc_le hP t S kk

theorem uH_le {P' : ℕ → ℕ} {n : ℕ} (hP : ∀ l, P' l < n) (km : ℕ) (y0 : ℕ → ℕ) (r0 t : ℕ) :
    uH km y0 r0 P' n t ≤ t * (km * 2 ^ (n * n + 1)) := by
  unfold uH
  calc _ ≤ ∑ _s ∈ Finset.range t, km * 2 ^ (n * n + 1) := Finset.sum_le_sum fun s _ =>
          (edgesN_le hP s _ _).trans (Nat.mul_le_mul_right _ (by omega))
    _ = t * (km * 2 ^ (n * n + 1)) := by simp

theorem unP_get {B km : ℕ} {P' : ℕ → ℕ} (hP : ∀ l, P' l < B) {t i : ℕ} (hi : i + 1 < km - t) :
    unP B km P' t / B ^ (i + 1) % B = P' (t + 1 + i) := by
  unfold unP
  rw [arr_get (fun l _ => hP (t + l)) hi]
  congr 1; omega

theorem unP_mod {B km : ℕ} {P' : ℕ → ℕ} (hP : ∀ l, P' l < B) {t : ℕ} (ht : t < km) :
    unP B km P' t % B = P' t := by
  have := arr_get (B := B) (f := fun l => P' (t + l)) (L := km - t) (t := 0) (fun l _ => hP (t + l)) (by omega)
  simpa [unP] using this

theorem arr_div_base {B L : ℕ} {f : ℕ → ℕ} (hf0 : f 0 < B) : arr B f (L + 1) / B = arr B (fun l => f (l + 1)) L := by
  have hB : 0 < B := by omega
  have h1 : arr B f (L + 1) = f 0 + B * arr B (fun l => f (l + 1)) L := by
    unfold arr
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [pow_succ]; ring
  rw [h1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hf0, zero_add]

theorem unP_succ {B km : ℕ} {P' : ℕ → ℕ} (hP : ∀ l, P' l < B) {t : ℕ} (ht : t < km) :
    unP B km P' t / B = unP B km P' (t + 1) := by
  unfold unP
  obtain ⟨k, hk⟩ : ∃ k, km - t = k + 1 := ⟨km - t - 1, by omega⟩
  rw [hk, arr_div_base (f := fun l => P' (t + l)) (hP _), show km - (t + 1) = k by omega]
  congr 1; funext l; congr 1; omega

/-- The remaining degrees, read as a vector, are the unranking state's. -/
theorem dg_unY {B km : ℕ} {y0 : ℕ → ℕ} {r0 : ℕ} (hy : ∀ i, y0 i < B) (hz : ∀ i, km ≤ i → y0 i = 0) (t : ℕ) :
    ∀ l, dg B (unY B km y0 r0 t) l = (uSt km y0 r0 t).1 l := by
  intro l
  unfold unY
  rw [dg_arr (uSt_lt km y0 r0 hy t)]
  split_ifs with hl
  · rfl
  · exact (uSt_zero_beyond km y0 r0 hz t l (by omega)).symm

/-- **The child of the chosen mask** is the next remaining degrees. -/
theorem unY_succ {B km : ℕ} {y0 : ℕ → ℕ} {r0 : ℕ} (hy : ∀ i, y0 i < B) (hz : ∀ i, km ≤ i → y0 i = 0) {t : ℕ}
    (ht : t < km) :
    arr B (BaseCount.decN (dg B (unY B km y0 r0 t)) (uSel km y0 r0 t)) (km - t - 1) = unY B km y0 r0 (t + 1) := by
  have h := dg_unY (r0 := r0) hy hz t
  have he : dg B (unY B km y0 r0 t) = (uSt km y0 r0 t).1 := funext h
  rw [he]
  unfold unY
  rw [uSt_succ, show km - (t + 1) = km - t - 1 by omega]

/-- One mask of an unranking step: its weight from the table, then one step of the pick scan. -/
def unMask : LS NBB :=
  .seq (.assign (KX 3) (ev (GX 18))) (.seq (.assign (KX 4) (ev (GX 16))) (.seq (bChildL) (.seq (bHistL) (.seq (getL (KX 22) (GX 10) (GX 8) (KX 18) (KX 23)) (.seq (.assign (GX 23) (emul (ev (KX 17)) (ev (KX 22)))) (.seq (.assign (KX 24) (eeqz (ev (GX 21)))) (.seq (.assign (KX 25) (elt (ev (GX 17)) (ev (GX 23)))) (.seq (.assign (KX 26) (emul (ev (KX 24)) (ev (KX 25)))) (.seq (.assign (GX 22) (eadd (ev (GX 22)) (emul (ev (KX 26)) (ev (GX 16))))) (.seq (.assign (GX 17) (esub (ev (GX 17)) (emul (emul (ev (KX 24)) (esub (ec 1) (ev (KX 25)))) (ev (GX 23))))) (.seq (.assign (GX 21) (eadd (ev (GX 21)) (ev (KX 26)))) (.seq (.assign (KX 24) (ec 0)) (.seq (.assign (KX 25) (ec 0)) (.seq (.assign (KX 26) (ec 0)) (.seq (.assign (GX 23) (ec 0)) (.seq (.assign (KX 17) (ec 0)) (.seq (.assign (KX 13) (ec 0)) (.seq (.assign (KX 18) (ec 0)) (.seq (.assign (KX 22) (ec 0)) (.seq (.assign (KX 3) (ec 0)) (.assign (GX 16) (eadd (ev (GX 16)) (ec 1)))))))))))))))))))))))

/-- The step bound of one unranking mask. -/
def SUMask (km kk : ℕ) : ℕ := 606 * kk + km * (126 * kk + 400 + 6) + 12 * 4 ^ km + 3000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_unMask {V km B BT q4 ty P Y T NM CD R YR PR H0 kk : ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ} {q : ℕ} (hq : q < NM)
    (hb : DPB V km B BT q4) (hkk : kk + 1 ≤ km) (hNM : NM ≤ 2 ^ km)
    (hg : ∀ x ∈ [ty, P, Y, T, CD, R, YR, PR, H0], x ≤ V) (ht : msz t ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run unMask
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 (q + 1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SUMask km kk) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hY, hT, hCD, hR, hYR, hPR, hH0⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : km ≤ V := by have := hb.hkmV; omega
  have hV1 : 1 ≤ Nat.size V := Nat.size_pos.2 (by omega)
  have hBk : B ^ (kk + 1) ≤ V := hb.powB (by omega)
  have h2k : 2 ^ (km + kk) ≤ V := hb.pow2 (by omega)
  have h4 : 4 ^ km ≤ V := by rw [← four_pow]; exact hb.pow2 le_rfl
  have hNMV : NM * BT ≤ V := (Nat.mul_le_mul_right _ hNM).trans (hb.nmBT le_rfl)
  have hNMV' : NM ≤ V := (Nat.le_mul_of_pos_right NM hb.BT1).trans hNMV
  have hV1' : 1 ≤ V := by have := hb.hkmV; omega
  have hqV : q + 1 ≤ V := by have := Nat.le_mul_of_pos_right NM hb.BT1; omega
  have hZA : arr B (BaseCount.decN (dg B YR) q) kk ≤ V := (arr_decN_lt hb.hB YR q kk).le.trans (hb.powB (by omega))
  have hvd : vdF B YR kk q ≤ V := (vdF_le B YR kk q).trans (by omega)
  have hcc : ccM B km kk YR q < 4 ^ km := ccM_lt (by omega)
  have hccV : ccM B km kk YR q ≤ V := hcc.le.trans h4
  have hPV : BT ^ ccM B km kk YR q ≤ V := hb.powT (by rw [hb.hq4]; omega)
  have htv : T / BT ^ ccM B km kk YR q % BT ≤ V := (Nat.mod_lt _ (by have := hb.BT1; omega)).le.trans hBTV
  have hwq : wM B km kk YR T BT q ≤ V := (wM_le hb.BT1 _ _ _ _ _ _).trans hBTV
  have hf0 := pickSt_fst_le (wM B km kk YR T BT) R q
  have hf1 := pickSt_fst_le (wM B km kk YR T BT) R (q + 1)
  have hs0 := pickSt_sel_le (wM B km kk YR T BT) R q
  have hs1 := pickSt_sel_le (wM B km kk YR T BT) R (q + 1)
  have hr0 := pickSt_rk_le (wM B km kk YR T BT) R q
  have hr1 := pickSt_rk_le (wM B km kk YR T BT) R (q + 1)
  have he1 : (decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat ≤ 1 := Bool.toNat_le _
  have hq1 : (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat ≤ 1 := Bool.toNat_le _
  have hq2 : (decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat ≤ V := by nlinarith
  have c1 := (LS.Run.assign (a := NBB) (KX 3) (ev (GX 18)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 4) (ev (GX 16)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR q 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := run_bChildL (V := V) (B := B) (km := km) (kk := kk) (X := YR) (mask := q) (cs := 0) (z := 0) (len := 0) (pw2 := 0) (cc := 0) (vv := 0) (p2 := 0) (zs := 0) (tv := 0) (tp := 0) (e1 := 0) (q1 := 0) (q2 := 0) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0)) (a := a)
    hb.hB hBk hYR (by omega) (by omega) (by omega) (by ltac) ht (by gtac) ha
  have c4 := (run_bHistL (V := V) (B := B) (km := km) (kk := kk) (Zv := arr B (BaseCount.decN (dg B YR) q) kk) (Wv := YR) (mk := 0) (cs := 0) (z := 0) (len := 0) (pw2 := 0) (x0 := 0) (xs := 0) (cnt := 0) (bad := 0) (pz := 0) (bt := 0) (xx := 0) (vd := vdF B YR kk q) (tv := 0) (tp := 0) (e1 := 0) (q1 := 0) (q2 := 0) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0)) (a := a)
    hb.hB hb.hBV h2k hZA (by omega) (by omega) (by ltac) ht (by gtac) ha).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 0 0 0 0 0)) rfl
  have c5 := (LS.Run.getL (KX 22) (GX 10) (GX 8) (KX 18) (KX 23) (by decide) (by decide) (by decide) (by decide)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 0 0 0 0 0)) (by bsimp) (W := Nat.size V) (by btac) hV1 (by bsimp; exact Nat.size_le_size hPV)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp)
  replace c5 := c5.mono (S' := 12 * 4 ^ km + 18) (by bsimp; omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 23) (emul (ev (KX 17)) (ev (KX 22))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 24) (eeqz (ev (GX 21))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 25) (elt (ev (GX 17)) (ev (GX 23))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (KX 26) (emul (ev (KX 24)) (ev (KX 25))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (GX 22) (eadd (ev (GX 22)) (emul (ev (KX 26)) (ev (GX 16)))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R q).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by bsimp; rw [pickSt_sel_succ] <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (GX 17) (esub (ev (GX 17)) (emul (emul (ev (KX 24)) (esub (ec 1) (ev (KX 25)))) (ev (GX 23)))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R q).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by bsimp; rw [pickSt_rk_succ] <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NBB) (GX 21) (eadd (ev (GX 21)) (ev (KX 26))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R q).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by bsimp; rw [pickSt_fst_succ] <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NBB) (KX 24) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by bsimp <;> rfl)
  replace c13 := c13.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NBB) (KX 25) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 ((decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat) ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by bsimp <;> rfl)
  replace c14 := c14.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NBB) (KX 26) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 ((decide ((pickSt (wM B km kk YR T BT) R q).1 = 0)).toNat * (decide ((pickSt (wM B km kk YR T BT) R q).2.2 < wM B km kk YR T BT q)).toNat))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c15 := c15.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := (LS.Run.assign (a := NBB) (GX 23) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) (wM B km kk YR T BT q) 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c16 := c16.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c17 := (LS.Run.assign (a := NBB) (KX 17) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 (vdF B YR kk q) (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 0 (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c17 := c17.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c18 := (LS.Run.assign (a := NBB) (KX 13) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B YR) q) kk) 0 0 0 0 (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c18 := c18.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c19 := (LS.Run.assign (a := NBB) (KX 18) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (ccM B km kk YR q) 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c19 := c19.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c20 := (LS.Run.assign (a := NBB) (KX 22) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (T / BT ^ ccM B km kk YR q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c20 := c20.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c21 := (LS.Run.assign (a := NBB) (KX 3) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk YR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c21 := c21.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c22 := (LS.Run.assign (a := NBB) (GX 16) (eadd (ev (GX 16)) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 q ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 (q + 1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.2) YR PR H0 ((pickSt (wM B km kk YR T BT) R (q + 1)).1) ((pickSt (wM B km kk YR T BT) R (q + 1)).2.1) 0 0 0 0 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c22 := c22.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16.seq (c17.seq (c18.seq (c19.seq (c20.seq (c21.seq (c22)))))))))))))))))))))).mono (by unfold SUMask; omega) le_rfl

/-- One position of an unranking step: the edges to it if its mask bit is set. -/
def edgeBody : LS NBB :=
  .seq (.assign (GX 27) (emod (ev (GX 25)) (ev (GX 2)))) (.seq (.assign (KX 24) (eadd (emul (ev (GX 24)) (ev (TX 0))) (ev (GX 27)))) (.seq (powLp (KX 25) (KX 24) 2) (.seq (.assign (KX 24) (eadd (emul (ev (GX 27)) (ev (TX 0))) (ev (GX 24)))) (.seq (powLp (KX 26) (KX 24) 2) (.seq (.assign (GX 20) (eadd (ev (GX 20)) (emul (emod (ev (GX 26)) (ec 2)) (eadd (ev (KX 25)) (ev (KX 26)))))) (.seq (.assign (GX 26) (ediv (ev (GX 26)) (ec 2))) (.seq (.assign (GX 25) (ediv (ev (GX 25)) (ev (GX 2)))) (.seq (.assign (GX 27) (ec 0)) (.seq (.assign (KX 24) (ec 0)) (.seq (.assign (KX 25) (ec 0)) (.assign (KX 26) (ec 0))))))))))))

/-- The step bound of one edge position. -/
def SEdge (n : ℕ) : ℕ := 2 * (12 * (n * n) + 10) + 1500

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_edgeBody {V km B BT q4 ty P Y T NM CD R YR PR H0 kk n u S : ℕ} {P' : ℕ → ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ}
    {i : ℕ} (hi : i < kk) (hb : DPB V km B BT q4) (htn : t 0 = n) (hP' : ∀ l, P' l < n)
    (hpv : ∀ i < kk, PR / B ^ (i + 1) % B = P' (u + 1 + i)) (hnn : 2 ^ (n * n) ≤ V) (hH : H0 + kk * 2 ^ (n * n + 1) ≤ V)
    (hS : S ≤ V) (hg : ∀ x ∈ [ty, P, Y, T, NM, CD, R, YR, PR, kk], x ≤ V) (ht : msz t ≤ Nat.size V)
    (ha : msz a ≤ Nat.size V) :
    LS.Run edgeBody
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ ((i + 1) + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SEdge n) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hY, hT, hNM, hCD, hR, hYR, hPR, hkk⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : km ≤ V := by have := hb.hkmV; omega
  have hnn' : n * n ≤ V := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans hnn
  have hle1 : P' u * n + P' (u + 1 + i) ≤ n * n := by have := hP' u; have := hP' (u + 1 + i); nlinarith
  have hle2 : P' (u + 1 + i) * n + P' u ≤ n * n := by have := hP' u; have := hP' (u + 1 + i); nlinarith
  have hx1 : 2 ^ (P' u * n + P' (u + 1 + i)) ≤ V := by
    have := hP' u; have := hP' (u + 1 + i)
    exact (Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans hnn
  have hx2 : 2 ^ (P' (u + 1 + i) * n + P' u) ≤ V := by
    have := hP' u; have := hP' (u + 1 + i)
    exact (Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans hnn
  have he1 : P' u * n + P' (u + 1 + i) ≤ V := by
    have := hP' u; have := hP' (u + 1 + i); have : P' u * n + P' (u + 1 + i) ≤ n * n := by nlinarith
    omega
  have he2 : P' (u + 1 + i) * n + P' u ≤ V := by
    have := hP' u; have := hP' (u + 1 + i); have : P' (u + 1 + i) * n + P' u ≤ n * n := by nlinarith
    omega
  have hpu : P' u ≤ V := by have := hP' u; omega
  have hpi : P' (u + 1 + i) ≤ V := by have := hP' (u + 1 + i); omega
  have hea0 : H0 + eAcc P' n u S i ≤ V := (Nat.add_le_add_left ((eAcc_le hP' u S i).trans (Nat.mul_le_mul_right _ hi.le)) _).trans hH
  have hea1 : H0 + eAcc P' n u S (i + 1) ≤ V :=
    (Nat.add_le_add_left ((eAcc_le hP' u S (i + 1)).trans (Nat.mul_le_mul_right _ hi)) _).trans hH
  have hs0 : S / 2 ^ i ≤ V := (Nat.div_le_self _ _).trans hS
  have hs1 : S / 2 ^ (i + 1) ≤ V := (Nat.div_le_self _ _).trans hS
  have hp0 : PR / B ^ (i + 1) ≤ V := (Nat.div_le_self _ _).trans hPR
  have hp1 : PR / B ^ (i + 1 + 1) ≤ V := (Nat.div_le_self _ _).trans hPR
  have c1 := (LS.Run.assign (a := NBB) (GX 27) (emod (ev (GX 25)) (ev (GX 2))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [hpv i hi] <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 24) (eadd (emul (ev (GX 24)) (ev (TX 0))) (ev (GX 27))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' u * n + P' (u + 1 + i)) 0 0)) (by bsimp; rw [htn] <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.powLp (a := NBB) (dst := (KX 25)) (src := (KX 24)) (by decide) 2 (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' u * n + P' (u + 1 + i)) 0 0)) (W := Nat.size V) (by btac)
    (fun j hj => by bsimp at hj; exact Nat.size_le_size ((Nat.pow_le_pow_right (by norm_num) hj).trans hx1))).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' u * n + P' (u + 1 + i)) (2 ^ (P' u * n + P' (u + 1 + i))) 0)) (by bsimp)
  replace c3 := c3.mono (S' := 12 * (n * n) + 10) (by bsimp; omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (KX 24) (eadd (emul (ev (GX 27)) (ev (TX 0))) (ev (GX 24))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' u * n + P' (u + 1 + i)) (2 ^ (P' u * n + P' (u + 1 + i))) 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) 0)) (by bsimp; rw [htn] <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.powLp (a := NBB) (dst := (KX 26)) (src := (KX 24)) (by decide) 2 (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) 0)) (W := Nat.size V) (by btac)
    (fun j hj => by bsimp at hj; exact Nat.size_le_size ((Nat.pow_le_pow_right (by norm_num) hj).trans hx2))).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp)
  replace c5 := c5.mono (S' := 12 * (n * n) + 10) (by bsimp; omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 20) (eadd (ev (GX 20)) (emul (emod (ev (GX 26)) (ec 2)) (eadd (ev (KX 25)) (ev (KX 26))))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S i) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp; rw [eAcc_succ'] <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (GX 26) (ediv (ev (GX 26)) (ec 2)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ i) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ (i + 1)) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp; rw [div_pow_succ'] <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (GX 25) (ediv (ev (GX 25)) (ev (GX 2))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1)) (S / 2 ^ (i + 1)) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp; rw [div_pow_succ'] <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (GX 27) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) (P' (u + 1 + i))) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (KX 24) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (P' (u + 1 + i) * n + P' u) (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (KX 25) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (2 ^ (P' u * n + P' (u + 1 + i))) (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (2 ^ (P' (u + 1 + i) * n + P' u)))) (by bsimp <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NBB) (KX 26) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (2 ^ (P' (u + 1 + i) * n + P' u)))) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 NM CD 0 0 0 R YR PR (H0 + eAcc P' n u S (i + 1)) 0 S 0 (P' u) (PR / B ^ (i + 1 + 1)) (S / 2 ^ (i + 1)) 0) a (kS B km kk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12)))))))))))).mono (by unfold SEdge; omega) le_rfl

/-- **One unranking step**: pick the mask, move to its child, write its edges. -/
def unStep : LS NBB :=
  .seq (.assign (KX 2) (esub (esub (ev (GX 1)) (ev (GX 13))) (ec 1))) (.seq (powLp (GX 12) (KX 2) 2) (.seq (.rep (ev (GX 12)) unMask) (.seq (.assign (GX 21) (ec 0)) (.seq (.assign (GX 16) (ec 0)) (.seq (.assign (KX 3) (ev (GX 18))) (.seq (.assign (KX 4) (ev (GX 22))) (.seq (bChildL) (.seq (.assign (GX 18) (ev (KX 13))) (.seq (.assign (KX 13) (ec 0)) (.seq (.assign (KX 17) (ec 0)) (.seq (.assign (KX 3) (ec 0)) (.seq (.assign (GX 24) (emod (ev (GX 19)) (ev (GX 2)))) (.seq (.assign (GX 25) (ediv (ev (GX 19)) (ev (GX 2)))) (.seq (.assign (GX 26) (ev (GX 22))) (.seq (.rep (ev (KX 2)) edgeBody) (.seq (.assign (GX 19) (ediv (ev (GX 19)) (ev (GX 2)))) (.seq (.assign (GX 24) (ec 0)) (.seq (.assign (GX 25) (ec 0)) (.seq (.assign (GX 26) (ec 0)) (.seq (.assign (GX 22) (ec 0)) (.seq (.assign (GX 12) (ec 0)) (.seq (.assign (KX 2) (ec 0)) (.assign (GX 13) (eadd (ev (GX 13)) (ec 1)))))))))))))))))))))))))

/-- The step bound of one unranking step. -/
def SUStep (km n : ℕ) : ℕ := 12 * km + 2 ^ km * (SUMask km km + 6) + 606 * km + km * (SEdge n + 6) + 3000

theorem SUMask_mono {km kk kk' : ℕ} (h : kk ≤ kk') : SUMask km kk ≤ SUMask km kk' := by
  unfold SUMask
  have : km * (126 * kk + 400 + 6) ≤ km * (126 * kk' + 400 + 6) := Nat.mul_le_mul_left _ (by omega)
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem run_unStep {V km B BT q4 ty P Y T n r0 : ℕ} {y0 P' : ℕ → ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ} {u : ℕ}
    (hu : u < km) (hb : DPB V km B BT q4) (htn : t 0 = n) (hP'n : ∀ l, P' l < n) (hnB : n < B)
    (hym : ∀ i, y0 i < km) (hz : ∀ i, km ≤ i → y0 i = 0) (hr0 : r0 < gcN km y0)
    (hTab : ∀ c', c' < q4 → dlen km c' ≤ km → T / BT ^ c' % BT = BaseCount.tval km c')
    (hnn : 2 ^ (n * n) ≤ V) (hHB : km * (km * 2 ^ (n * n + 1)) ≤ V) (hr0V : r0 ≤ V)
    (hg : ∀ x ∈ [ty, P, Y, T], x ≤ V) (ht : msz t ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run unStep
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 (u + 1) 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SUStep km n) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hY, hT⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : km ≤ V := by have := hb.hkmV; omega
  have huV : u + 1 ≤ V := by omega
  have hPB : ∀ l, P' l < B := fun l => (hP'n l).trans hnB
  have hyB : ∀ i, y0 i < B := fun i => (hym i).trans_le hb.hkmB
  have hnmV : 2 ^ (km - u - 1) ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hb.h2
  have hPS : pickSt (wM B km (km - u - 1) (unY B km y0 r0 u) T BT) ((uSt km y0 r0 u).2) (2 ^ (km - u - 1)) = (1, uSel km y0 r0 u, (uSt km y0 r0 (u + 1)).2) := by
    have hw : wM B km (km - u - 1) (unY B km y0 r0 u) T BT = wtN (km - u - 1) (uSt km y0 r0 u).1 :=
      funext (wM_eqX hb.hB hb.hkmB (dg_unY hyB hz u) (fun l => uSt_lt km y0 r0 hym u l) (by omega) hb.hq4 hTab)
    rw [hw]
    have hv := uSt_valid km y0 r0 hr0 u hu.le
    rw [show km - u = km - u - 1 + 1 by omega] at hv
    rw [pickSt_found hv]
    rfl
  have hsel : uSel km y0 r0 u ≤ V := by
    have := pickSt_sel_le (wM B km (km - u - 1) (unY B km y0 r0 u) T BT) ((uSt km y0 r0 u).2) (2 ^ (km - u - 1))
    rw [hPS] at this; exact this.trans hnmV
  have hrk0 : (uSt km y0 r0 u).2 ≤ V := (uSt_rk_le km y0 r0 u).trans hr0V
  have hrk1 : (uSt km y0 r0 (u + 1)).2 ≤ V := (uSt_rk_le km y0 r0 (u + 1)).trans hr0V
  have hUYlt : ∀ s, unY B km y0 r0 s < B ^ (km - s) := fun s => arr_le (fun l _ => uSt_lt km y0 r0 hyB s l) hb.hB
  have hUY0 : unY B km y0 r0 u ≤ V := (hUYlt u).le.trans (hb.powB (by omega))
  have hUY1 : unY B km y0 r0 (u + 1) ≤ V := (hUYlt (u + 1)).le.trans (hb.powB (by omega))
  have hUPlt : ∀ s, unP B km P' s < B ^ (km - s) := fun s => arr_le (fun l _ => hPB _) hb.hB
  have hUP0 : unP B km P' u ≤ V := (hUPlt u).le.trans (hb.powB (by omega))
  have hUP1 : unP B km P' (u + 1) ≤ V := (hUPlt (u + 1)).le.trans (hb.powB (by omega))
  have hUH : ∀ s ≤ km, uH km y0 r0 P' n s ≤ s * (km * 2 ^ (n * n + 1)) := fun s _ => uH_le hP'n km y0 r0 s
  have hHe : uH km y0 r0 P' n u + (km - u - 1) * 2 ^ (n * n + 1) ≤ V := by
    have h1 := hUH u hu.le
    have h2 : (km - u - 1) * 2 ^ (n * n + 1) ≤ km * 2 ^ (n * n + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 : u * (km * 2 ^ (n * n + 1)) + km * 2 ^ (n * n + 1) ≤ km * (km * 2 ^ (n * n + 1)) := by
      have : u * (km * 2 ^ (n * n + 1)) + km * 2 ^ (n * n + 1) = (u + 1) * (km * 2 ^ (n * n + 1)) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hUH0 : uH km y0 r0 P' n u ≤ V := by omega
  have hUH1 : uH km y0 r0 P' n (u + 1) ≤ V := (hUH (u + 1) (by omega)).trans ((Nat.mul_le_mul_right _ (by omega)).trans hHB)
  have hZB : arr B (BaseCount.decN (dg B (unY B km y0 r0 u)) (uSel km y0 r0 u)) (km - u - 1) ≤ V := (arr_decN_lt hb.hB _ _ _).le.trans (hb.powB (by omega))
  have hvdB : vdF B (unY B km y0 r0 u) (km - u - 1) (uSel km y0 r0 u) ≤ V := (vdF_le _ _ _ _).trans (by omega)
  have hpu : P' u ≤ V := (hPB u).le.trans hBV
  have hps0 : unP B km P' u / B ^ (0 + 1) ≤ V := (Nat.div_le_self _ _).trans hUP0
  have hps1 : unP B km P' u / B ^ (km - u - 1 + 1) ≤ V := (Nat.div_le_self _ _).trans hUP0
  have hms0 : uSel km y0 r0 u / 2 ^ 0 ≤ V := (Nat.div_le_self _ _).trans hsel
  have hms1 : uSel km y0 r0 u / 2 ^ (km - u - 1) ≤ V := (Nat.div_le_self _ _).trans hsel
  have hea : uH km y0 r0 P' n u + eAcc P' n u (uSel km y0 r0 u) (km - u - 1) ≤ V :=
    (Nat.add_le_add_left (eAcc_le hP'n u _ _) _).trans hHe
  have hsm : 2 ^ (km - u - 1) * (SUMask km (km - u - 1) + 6) ≤ 2 ^ km * (SUMask km km + 6) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by have := SUMask_mono (km := km) (show km - u - 1 ≤ km by omega); omega)
  have hse : (km - u - 1) * (SEdge n + 6) ≤ km * (SEdge n + 6) := Nat.mul_le_mul_right _ (by omega)
  have c1 := (LS.Run.assign (a := NBB) (KX 2) (esub (esub (ev (GX 1)) (ev (GX 13))) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.powLp (a := NBB) (dst := (GX 12)) (src := (KX 2)) (by decide) 2 (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (W := Nat.size V) (by btac)
    (fun j hj => by bsimp at hj; exact Nat.size_le_size ((Nat.pow_le_pow_right (by norm_num) hj).trans hnmV))).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp)
  replace c2 := c2.mono (S' := 12 * km + 10) (by bsimp; omega) le_rfl
  have c3 := LS.Run.rep (n := ev (GX 12)) (s := unMask) (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := 2 ^ (km - u - 1))
    (fun q => bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 q ((pickSt (wM B km (km - u - 1) (unY B km y0 r0 u) T BT) ((uSt km y0 r0 u).2) q).2.2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) ((pickSt (wM B km (km - u - 1) (unY B km y0 r0 u) T BT) ((uSt km y0 r0 u).2) q).1) ((pickSt (wM B km (km - u - 1) (unY B km y0 r0 u) T BT) ((uSt km y0 r0 u).2) q).2.1) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [pickSt_zero]) (by bsimp) (fun j hj => run_unMask (V := V) (km := km) (B := B) (BT := BT) (q4 := q4) (ty := ty) (P := P) (Y := Y) (T := T) (NM := 2 ^ (km - u - 1)) (CD := u) (R := (uSt km y0 r0 u).2) (YR := unY B km y0 r0 u) (PR := unP B km P' u) (H0 := uH km y0 r0 P' n u) (kk := km - u - 1) (t := t) (a := a) hj hb (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by ltac) ht ha) (by btac)
  have c4 := c3.congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 (2 ^ (km - u - 1)) ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 1 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by simp only [hPS])
  have c5 := (LS.Run.assign (a := NBB) (GX 21) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 (2 ^ (km - u - 1)) ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 1 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 (2 ^ (km - u - 1)) ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 16) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 (2 ^ (km - u - 1)) ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 3) (ev (GX 18)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 4) (ev (GX 22)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) (uSel km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := run_bChildL (V := V) (B := B) (km := km) (kk := km - u - 1) (X := unY B km y0 r0 u) (mask := uSel km y0 r0 u) (cs := 0) (z := 0) (len := 0) (pw2 := 0) (cc := 0) (vv := 0) (p2 := 0) (zs := 0) (tv := 0) (tp := 0) (e1 := 0) (q1 := 0) (q2 := 0) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0)) (a := a)
    hb.hB (hb.powB (by omega)) hUY0 hsel (by omega) (by omega) (by ltac) ht (by gtac) ha
  have c10 := (LS.Run.assign (a := NBB) (GX 18) (ev (KX 13)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B (unY B km y0 r0 u)) (uSel km y0 r0 u)) (km - u - 1)) 0 0 0 (vdF B (unY B km y0 r0 u) (km - u - 1) (uSel km y0 r0 u)) 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B (unY B km y0 r0 u)) (uSel km y0 r0 u)) (km - u - 1)) 0 0 0 (vdF B (unY B km y0 r0 u) (km - u - 1) (uSel km y0 r0 u)) 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [unY_succ hyB hz hu] <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (KX 13) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 (arr B (BaseCount.decN (dg B (unY B km y0 r0 u)) (uSel km y0 r0 u)) (km - u - 1)) 0 0 0 (vdF B (unY B km y0 r0 u) (km - u - 1) (uSel km y0 r0 u)) 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 (vdF B (unY B km y0 r0 u) (km - u - 1) (uSel km y0 r0 u)) 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NBB) (KX 17) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 (vdF B (unY B km y0 r0 u) (km - u - 1) (uSel km y0 r0 u)) 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NBB) (KX 3) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) (unY B km y0 r0 u) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c13 := c13.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NBB) (GX 24) (emod (ev (GX 19)) (ev (GX 2))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 (P' u) 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [unP_mod hPB hu] <;> rfl)
  replace c14 := c14.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NBB) (GX 25) (ediv (ev (GX 19)) (ev (GX 2))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 (P' u) 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ (0 + 1)) 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [zero_add, pow_one] <;> rfl)
  replace c15 := c15.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := (LS.Run.assign (a := NBB) (GX 26) (ev (GX 22)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ (0 + 1)) 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ (0 + 1)) (uSel km y0 r0 u / 2 ^ 0) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [pow_zero, Nat.div_one] <;> rfl)
  replace c16 := c16.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c17 := LS.Run.rep (n := ev (KX 2)) (s := edgeBody) (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ (0 + 1)) (uSel km y0 r0 u / 2 ^ 0) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := km - u - 1)
    (fun i => bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n u + eAcc P' n u (uSel km y0 r0 u) i) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ (i + 1)) (uSel km y0 r0 u / 2 ^ i) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [eAcc_zero, add_zero]) (by bsimp) (fun j hj => run_edgeBody (V := V) (km := km) (B := B) (BT := BT) (q4 := q4) (ty := ty) (P := P) (Y := Y) (T := T) (NM := 2 ^ (km - u - 1)) (CD := u) (R := (uSt km y0 r0 (u + 1)).2) (YR := unY B km y0 r0 (u + 1)) (PR := unP B km P' u) (H0 := uH km y0 r0 P' n u) (kk := km - u - 1) (n := n) (u := u) (S := uSel km y0 r0 u) (P' := P') (t := t) (a := a) hj hb htn hP'n (fun i hi => unP_get hPB (by omega)) hnn hHe hsel (by ltac) ht ha) (by btac)
  have c18 := c17.congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ ((km - u - 1) + 1)) (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by rw [uH_succ]; rfl)
  have c19 := (LS.Run.assign (a := NBB) (GX 19) (ediv (ev (GX 19)) (ev (GX 2))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' u) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ ((km - u - 1) + 1)) (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ ((km - u - 1) + 1)) (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [← unP_succ hPB hu] <;> rfl)
  replace c19 := c19.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c20 := (LS.Run.assign (a := NBB) (GX 24) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 (P' u) (unP B km P' u / B ^ ((km - u - 1) + 1)) (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 0 (unP B km P' u / B ^ ((km - u - 1) + 1)) (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c20 := c20.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c21 := (LS.Run.assign (a := NBB) (GX 25) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 0 (unP B km P' u / B ^ ((km - u - 1) + 1)) (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 0 0 (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c21 := c21.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c22 := (LS.Run.assign (a := NBB) (GX 26) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 0 0 (uSel km y0 r0 u / 2 ^ (km - u - 1)) 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c22 := c22.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c23 := (LS.Run.assign (a := NBB) (GX 22) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 (uSel km y0 r0 u) 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c23 := c23.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c24 := (LS.Run.assign (a := NBB) (GX 12) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 (2 ^ (km - u - 1)) u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c24 := c24.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c25 := (LS.Run.assign (a := NBB) (KX 2) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km (km - u - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c25 := c25.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c26 := (LS.Run.assign (a := NBB) (GX 13) (eadd (ev (GX 13)) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 (u + 1) 0 0 0 ((uSt km y0 r0 (u + 1)).2) (unY B km y0 r0 (u + 1)) (unP B km P' (u + 1)) (uH km y0 r0 P' n (u + 1)) 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c26 := c26.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16.seq (c18.seq (c19.seq (c20.seq (c21.seq (c22.seq (c23.seq (c24.seq (c25.seq (c26)))))))))))))))))))))))).mono (by simp only [ev, RM.LE.steps]; unfold SUStep; omega) le_rfl

/-- **The unranking** of the rank in the auxiliary register `3`. -/
def unL : LS NBB :=
  .seq (.assign (GX 18) (ev (GX 4))) (.seq (.assign (GX 19) (ev (GX 3))) (.seq (.assign (GX 17) (ev (AX 3))) (.seq (.assign (AX 1) (ec 0)) (.seq (.assign (AX 3) (ec 0)) (.seq (.rep (ev (GX 1)) unStep) (.seq (.assign (GX 17) (ec 0)) (.seq (.assign (GX 13) (ec 0)) (.seq (.assign (GX 18) (ec 0)) (.assign (GX 19) (ec 0))))))))))

/-- The step bound of the unranking. -/
def SUn (km n : ℕ) : ℕ := km * (SUStep km n + 6) + 1000

theorem msz_aX_le_zero {W : ℕ} : msz (aX 0 0 0 0 0 0 0 0 0 0 0 0) ≤ W := by
  have := msz_aX_le (V := 0) (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a5 := 0) (a6 := 0) (a7 := 0) (a8 := 0)
    (a9 := 0) (a10 := 0) (a11 := 0) (by simp)
  simp at this; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_unL {V km B BT q4 ty P Y T n r0 N : ℕ} {y0 P' : ℕ → ℕ} {t : Fin 14 → ℕ}
    (hb : DPB V km B BT q4) (htn : t 0 = n) (hP'n : 0 < km → ∀ l, P' l < n) (hnB : n < B)
    (hym : ∀ i < km, y0 i < km) (hz : ∀ i, km ≤ i → y0 i = 0) (hr0 : r0 < gcN km y0)
    (hTab : ∀ c', c' < q4 → dlen km c' ≤ km → T / BT ^ c' % BT = BaseCount.tval km c')
    (hnn : 2 ^ (n * n) ≤ V) (hHB : km * (km * 2 ^ (n * n + 1)) ≤ V) (hr0V : r0 ≤ V) (hNV : N ≤ V)
    (hY0 : Y = arr B y0 km) (hP0 : P = arr B P' km)
    (hg : ∀ x ∈ [ty, P, Y, T], x ≤ V) (ht : msz t ≤ Nat.size V) :
    LS.Run unL
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SUn km n) (Nat.size V) := by
  have hym' : ∀ {u}, u < km → ∀ i, y0 i < km := fun hu i => by
    by_cases hi : i < km
    · exact hym i hi
    · rw [hz i (by omega)]; omega
  have hg' := hg
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg'
  obtain ⟨hty, hP, hY, hT⟩ := hg'
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : km ≤ V := by have := hb.hkmV; omega
  have hUH : uH km y0 r0 P' n km ≤ V := by
    rcases Nat.eq_zero_or_pos km with h0 | hpos
    · subst h0; rw [uH_zero]; exact Nat.zero_le _
    · exact (uH_le (hP'n hpos) km y0 r0 km).trans hHB
  have hrk : (uSt km y0 r0 km).2 ≤ V := (uSt_rk_le km y0 r0 km).trans hr0V
  have hUY : unY B km y0 r0 km ≤ V := by unfold unY; rw [Nat.sub_self]; simp [arr]
  have hUP : unP B km P' km ≤ V := by unfold unP; rw [Nat.sub_self]; simp [arr]
  have ha : msz (aX 0 N 0 r0 0 0 0 0 0 0 0 0) ≤ Nat.size V := msz_aX_le (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have ha2 : msz (aX 0 0 0 r0 0 0 0 0 0 0 0 0) ≤ Nat.size V := msz_aX_le (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have ha0 : msz (aX 0 0 0 0 0 0 0 0 0 0 0 0) ≤ Nat.size V := msz_aX_le_zero
  have c1 := (LS.Run.assign (a := NBB) (GX 18) (ev (GX 4)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 Y 0 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (GX 19) (ev (GX 3)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 Y 0 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 Y P 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (GX 17) (ev (AX 3)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 Y P 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 r0 Y P 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (AX 1) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 r0 Y P 0 0 0 0 0 0 0 0) (aX 0 N 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 r0 Y P 0 0 0 0 0 0 0 0) (aX 0 0 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (AX 3) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 r0 Y P 0 0 0 0 0 0 0 0) (aX 0 0 0 r0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 r0 Y P 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := LS.Run.rep (n := ev (GX 1)) (s := unStep) (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 r0 Y P 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := km)
    (fun u => bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 u 0 0 0 ((uSt km y0 r0 u).2) (unY B km y0 r0 u) (unP B km P' u) (uH km y0 r0 P' n u) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by rw [hY0, hP0]; simp only [unY, unP, uSt, Nat.sub_zero, zero_add, uH_zero]) (by bsimp) (fun j hj => run_unStep hj hb htn (hP'n (by omega)) hnB (hym' hj) hz hr0 hTab hnn hHB hr0V (by ltac) ht (by simp only [msz_aX_le_zero])) (by btac)
  have c7 := (LS.Run.assign (a := NBB) (GX 17) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 km 0 0 0 ((uSt km y0 r0 km).2) (unY B km y0 r0 km) (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 km 0 0 0 0 (unY B km y0 r0 km) (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (GX 13) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 km 0 0 0 0 (unY B km y0 r0 km) (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 (unY B km y0 r0 km) (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (GX 18) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 (unY B km y0 r0 km) (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (GX 19) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 (unP B km P' km) (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 (uH km y0 r0 P' n km) 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10)))))))))).mono (by simp only [ev, RM.LE.steps]; unfold SUn; omega) le_rfl

end

end FullParams

end RegularSampling
