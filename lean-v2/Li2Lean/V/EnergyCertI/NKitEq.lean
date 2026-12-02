/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.V.EnergyCertI.NKit

@[expose] public section

/-!
# `fieldUBF = fieldUB` (proved once for the whole Energy cell family)
-/

namespace Li2Lean.V.EnergyCertI.NK

open Li2Lean.V.EnergyCertI.IK

theorem cdivF_eq (a b : Nat) : cdivF a b = cdivN a b := rfl
theorem nadd_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nmul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nsub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem ndiv_eq (a b : Nat) : Nat.div a b = a / b := rfl
theorem nmod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
theorem npow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
theorem iadd_eq (a b : Int) : Int.add a b = a + b := rfl
theorem isub_eq (a b : Int) : Int.sub a b = a - b := rfl
theorem ineg_eq (a : Int) : Int.neg a = -a := rfl
theorem imul_eq (a b : Int) : Int.mul a b = a * b := rfl
theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by rw [Nat.ble_eq]; exact h
theorem ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · rw [Nat.ble_eq] at hc; exact absurd hc h

theorem LP_lt : LP < 2 ^ (65 * 512) := by decide +kernel
theorem AP_lt : AP < 2 ^ (65 * 512) := by decide +kernel

theorem slot_big {P j : Nat} (hP : P < 2 ^ (65 * 512)) (hj : 512 ≤ j) : slot P j = 0 := by
  have h0 : Nat.shiftRight P (Nat.mul 65 j) = 0 := by
    change P >>> (65 * j) = 0
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le hP (Nat.pow_le_pow_right (by decide) (by omega))
  unfold slot
  rw [h0]
  rfl

theorem tabGet_big {t : List (List IV)} {j : Nat} (ht : t.length ≤ 32) (hj : 512 ≤ j) :
    tabGet t j = zero := by
  unfold tabGet
  have h1 : t.length ≤ j / 16 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1]

theorem logTab_len : logTab.length ≤ 32 := by decide +kernel
theorem atanTab_len : atanTab.length ≤ 32 := by decide +kernel

theorem logTab_small : ∀ j, j < 512 → tabN LP j = tabGet logTab j := by decide +kernel
theorem atanTab_small : ∀ j, j < 512 → tabN AP j = tabGet atanTab j := by decide +kernel

theorem tabN_logTab (j : Nat) : tabN LP j = tabGet logTab j := by
  rcases Nat.lt_or_ge j 512 with h | h
  · exact logTab_small j h
  · rw [tabGet_big logTab_len h]
    unfold tabN
    rw [slot_big LP_lt h]
    rfl

theorem tabN_atanTab (j : Nat) : tabN AP j = tabGet atanTab j := by
  rcases Nat.lt_or_ge j 512 with h | h
  · exact atanTab_small j h
  · rw [tabGet_big atanTab_len h]
    unfold tabN
    rw [slot_big AP_lt h]
    rfl

theorem blAux_cons (s : Nat) (ss : List Nat) (m acc : Nat) :
    blAux (s :: ss) m acc = blAux ss (bst s (m, acc)).1 (bst s (m, acc)).2 := by
  unfold bst
  rw [blAux]
  by_cases h : 2 ^ s ≤ m
  · rw [if_pos h, npow_eq, ble_true h]
    simp only [cond_true, nadd_eq]
    rw [show m.shiftRight s = m / 2 ^ s from Nat.shiftRight_eq_div_pow m s]
  · rw [if_neg h, npow_eq, ble_false h]
    rfl

theorem bitlenN_eq (m : Nat) : bitlenN m = bitlen m := by
  simp only [bitlen, blAux_cons]
  rfl

theorem logFbN_eq (m : Nat) : logFbN m = logFallback m := by
  simp only [logFbN, logFallback, cdivF_eq, Int.subNatNat_eq_coe, nmul_eq]
  rfl

theorem logDy3B_eq (m e p : Nat) :
    logDy3B m e p = add (add (smulInt (Int.ofNat e - Int.ofNat LB) L2I) (tabGet logTab (256 * m / p - 256)))
      (logSer 3 (256 * m - 256 * m / p * p) (256 * m / p * p)) := by
  rw [← tabN_logTab]
  simp only [logDy3B, logSer, logSerAux, add, smulInt, zero, tabN, cdivF_eq, L2I, LB, L2lo, L2hi,
    nmul_eq, nadd_eq, nsub_eq, ndiv_eq, nmod_eq, npow_eq, Int.ofNat_eq_natCast, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reducePow, Nat.zero_add, ite_true, ite_false, ↓reduceIte, decide_true, decide_false, Bool.and_true, Bool.true_and, (by decide : ((1 : Nat) = 0) = False), (by decide : ((0 : Nat) = 0) = True), (by decide : ((2 : Nat) = 0) = False)]
  by_cases he : 192 ≤ e
  · have hk : (0 : Int) ≤ (e : Int) - ((192 : Nat) : Int) := by omega
    simp only [ble_true he, hk, ↓reduceIte, cond_true, Int.subNatNat_eq_coe, Prod.mk.injEq]
    constructor <;> omega
  · have hk : ¬ (0 : Int) ≤ (e : Int) - ((192 : Nat) : Int) := by omega
    simp only [ble_false he, hk, ↓reduceIte, cond_false, Int.subNatNat_eq_coe, Prod.mk.injEq]
    constructor <;> omega

theorem logDy3_eq (m : Nat) : logDy3 m = logDy 3 m := by
  unfold logDy3 logDy
  rw [bitlenN_eq]
  simp only [npow_eq, nsub_eq, nmul_eq]
  by_cases h : 0 < m ∧ 2 ^ (bitlen m - 1) ≤ m ∧ m < 2 * 2 ^ (bitlen m - 1)
  · have hb : (Nat.blt 0 m && (Nat.ble (2 ^ (bitlen m - 1)) m && Nat.blt m (2 * 2 ^ (bitlen m - 1)))) = true := by
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
      exact h
    rw [hb, if_pos h, cond_true, logDy3B_eq]
  · have hb : (Nat.blt 0 m && (Nat.ble (2 ^ (bitlen m - 1)) m && Nat.blt m (2 * 2 ^ (bitlen m - 1)))) = false := by
      cases hc : (Nat.blt 0 m && (Nat.ble (2 ^ (bitlen m - 1)) m && Nat.blt m (2 * 2 ^ (bitlen m - 1))))
      · rfl
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
        exact absurd hc h
    rw [hb, if_neg h, cond_false, logFbN_eq]

theorem logQ3_eq (a : QF) : logQ3 a = logQ 3 a := by
  unfold logQ3 logQ
  simp only [nmul_eq, ndiv_eq, nsub_eq, cdivF_eq, logDy3_eq, iadd_eq]
  by_cases h : a.1.natAbs * SL / a.2 = 0
  · have hb : Nat.beq (a.1.natAbs * SL / a.2) 0 = true := by rw [h]; rfl
    rw [hb, if_pos h, cond_true, Int.subNatNat_eq_coe]
    rfl
  · have hb : Nat.beq (a.1.natAbs * SL / a.2) 0 = false := by
      cases hc : Nat.beq (a.1.natAbs * SL / a.2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) h
    rw [hb, if_neg h, cond_false]

theorem atanLe2_eq (a b : Nat) : atanLe2 a b = atanLe 2 a b := by
  simp only [atanLe2, atanLe, ← tabN_atanTab, atanSer, atanSerAux, add, zero, tabN, cdivF_eq, Int.subNatNat_eq_coe,
    nmul_eq, nadd_eq, nsub_eq, ndiv_eq, nmod_eq, npow_eq, Prod.mk.injEq, Int.ofNat_eq_natCast, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reducePow, Nat.zero_add, ite_true, ite_false, ↓reduceIte, decide_true, decide_false, Bool.and_true, Bool.true_and, (by decide : ((1 : Nat) = 0) = False), (by decide : ((0 : Nat) = 0) = True), (by decide : ((2 : Nat) = 0) = False)]
  constructor <;> omega

theorem atanQ2_eq (x : QF) : atanQ2 x = atanQ 2 x := by
  rcases x with ⟨n, d⟩
  cases n with
  | ofNat a =>
      have hnn : ¬ (Int.ofNat a < 0) := by rw [Int.ofNat_eq_natCast]; omega
      unfold atanQ2 atanQ
      dsimp only
      rw [if_neg hnn]
      change _ = (if a ≤ d then atanLe 2 a d else sub halfPiI (atanLe 2 d a))
      by_cases h : a ≤ d
      · rw [ble_true h, if_pos h, cond_true, atanLe2_eq]
      · rw [ble_false h, if_neg h, cond_false, atanLe2_eq]
        rfl
  | negSucc k =>
      have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      unfold atanQ2 atanQ
      dsimp only
      rw [if_pos hneg]
      change _ = neg (if k.succ ≤ d then atanLe 2 k.succ d else sub halfPiI (atanLe 2 d k.succ))
      by_cases h : k.succ ≤ d
      · rw [ble_true h, if_pos h, cond_true, atanLe2_eq]
        rfl
      · rw [ble_false h, if_neg h, cond_false, atanLe2_eq]
        rfl

/-! ## Glue equalities -/

theorem qaddG_eq (a b : QF) : qaddG a b = qadd a b := rfl
theorem qnegG_eq (a : QF) : qnegG a = qneg a := rfl
theorem qsubG_eq (a b : QF) : qsubG a b = qsub a b := rfl
theorem qmulG_eq (a b : QF) : qmulG a b = qmul a b := rfl
theorem qsqG_eq (a : QF) : qsqG a = qsq a := rfl
theorem qabsG_eq (a : QF) : qabsG a = qabs a := rfl
theorem qhalfG_eq (a : QF) : qhalfG a = qhalf a := rfl
theorem flG_eq (n : Int) (d : Nat) : flG n d = fl n d := rfl
theorem clG_eq (n : Int) (d : Nat) : clG n d = cl n d := rfl
theorem ofQG_eq (a : QF) : ofQG a = ofQ a := rfl
theorem addG_eq (I J : IV) : addG I J = add I J := rfl
theorem negG_eq (I : IV) : negG I = neg I := rfl
theorem subG_eq (I J : IV) : subG I J = sub I J := rfl

theorem nonnegB_eq (x : Int) : nonnegB x = decide (0 ≤ x) := by
  cases x with
  | ofNat n => simp only [nonnegB]; exact (decide_eq_true (Int.ofNat_nonneg n)).symm
  | negSucc n => simp only [nonnegB]; exact (decide_eq_false (Int.not_le.mpr (Int.negSucc_lt_zero n))).symm

theorem qdivG_eq (a b : QF) : qdivG a b = qdiv a b := by
  rcases b with ⟨n, d⟩
  cases n with
  | ofNat n =>
      have hnn : ¬ (Int.ofNat n < 0) := by rw [Int.ofNat_eq_natCast]; omega
      unfold qdivG qdiv
      rw [if_neg hnn]
      rfl
  | negSucc n =>
      unfold qdivG qdiv
      rw [if_pos (Int.negSucc_lt_zero n)]
      rfl

theorem qleG_eq (a b : QF) : qleG a b = qle a b := by
  unfold qleG qle
  change nonnegB (b.1 * Int.ofNat a.2 - a.1 * Int.ofNat b.2) = _
  rw [nonnegB_eq]
  exact decide_eq_decide.mpr Int.sub_nonneg

theorem qltG_eq (a b : QF) : qltG a b = qlt a b := by
  unfold qltG
  rw [qleG_eq]
  unfold qle qlt
  rw [← decide_not]
  exact decide_eq_decide.mpr Int.not_le

theorem smulIntG_eq (k : Int) (I : IV) : smulIntG k I = smulInt k I := by
  unfold smulIntG smulInt
  rw [nonnegB_eq]
  by_cases h : 0 ≤ k <;> simp [h] <;> exact ⟨rfl, rfl⟩

theorem smulQG_eq (c : QF) (I : IV) : smulQG c I = smulQ c I := by
  unfold smulQG smulQ
  rw [nonnegB_eq]
  by_cases h : 0 ≤ c.1 <;> simp [h] <;> exact ⟨rfl, rfl⟩

theorem sumIG_eq : ∀ (acc : IV) (l : List IV), sumIG acc l = l.foldl add acc
  | _, [] => rfl
  | acc, I :: l => sumIG_eq (addG acc I) l

theorem sumIG_zero (l : List IV) : sumIG zero l = sumI l := sumIG_eq zero l

end Li2Lean.V.EnergyCertI.NK

namespace Li2Lean.V.EnergyCertI

open IK NK

theorem logQ3_eq' (a : QF) : logQ3 a = logQ fieldMode.ntl a := logQ3_eq a

theorem atanQ2_eq' (x : QF) : atanQ2 x = atanQ fieldMode.nta x := atanQ2_eq x

theorem hsIF_eq (s : QF) : hsIF fieldMode s = hsI fieldMode s := by
  simp only [hsIF, hsI, logQ3_eq', qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem aIF_eq (s Y : QF) : aIF fieldMode s Y = aI fieldMode s Y := by
  simp only [aIF, aI, hsIF_eq, logQ3_eq', atanQ2_eq', qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem psiIF_eq (t0 t1 u : QF) (H : IV) : psiIF fieldMode t0 t1 u H = psiI fieldMode t0 t1 u H := by
  simp only [psiIF, psiI, hsIF_eq, qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem ubarIF_eq (pts : List CP) (t0 t1 : QF) : ubarIF fieldMode pts t0 t1 = ubarI fieldMode pts t0 t1 := by
  simp only [ubarIF, ubarI, psiIF_eq, hsIF_eq, qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem lamIF_eq (q : Nat) (t0 u : QF) : lamIF fieldMode q t0 u = lamI fieldMode q t0 u := by
  simp only [lamIF, lamI, logQ3_eq', qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem dlowIF_eq (q : Nat) (pts : List CP) (t0 : QF) : dlowIF fieldMode q pts t0 = dlowI fieldMode q pts t0 := by
  simp only [dlowIF, dlowI, lamIF_eq, qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem poiRealIF_eq (c : PR) (t0 t1 : QF) (lr : IV) :
    poiRealIF fieldMode c t0 t1 lr = poiRealI fieldMode c t0 t1 lr := by
  simp only [poiRealIF, poiRealI, logQ3_eq', qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem poiRealSumF_eq (pre : List PR) (t0 t1 : QF) (lr : IV) :
    poiRealSumF fieldMode pre t0 t1 lr = poiRealSum fieldMode pre t0 t1 lr := by
  simp only [poiRealSumF, poiRealSum, poiRealIF_eq, qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem uChainAtF_eq (pts : List CP) (X Y : QF) : uChainAtF fieldMode pts X Y = uChainAt fieldMode pts X Y := by
  simp only [uChainAtF, uChainAt, aIF_eq, qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem poiArcF_eq (c : PR) (Xm Ym Th : QF) : poiArcF fieldMode c Xm Ym Th = poiArc fieldMode c Xm Ym Th := by
  simp only [poiArcF, poiArc, logQ3_eq', qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

theorem fieldUBF_eq (D : IData) (q : Nat) (lr : IV) (p : FPiece) (a b : QF) :
    fieldUBF D q lr p a b = fieldUB D q lr p a b := by
  cases p <;>
    simp only [fieldUBF, fieldUB, fxUBF, fxUB, fvUBF, fvUB, fzNegUBF, fzNegUB, fzPosUBF, fzPosUB,
      fzArcUBF, fzArcUB, ubarIF_eq, dlowIF_eq, poiRealSumF_eq, uChainAtF_eq, poiArcF_eq, logQ3_eq', qaddG_eq, qnegG_eq, qsubG_eq, qmulG_eq, qsqG_eq, qabsG_eq, qhalfG_eq, qdivG_eq, qleG_eq, qltG_eq, ofQG_eq, addG_eq, negG_eq, subG_eq, smulIntG_eq, smulQG_eq, sumIG_zero]

/-- A field cell bound through the fast evaluator. -/
theorem hiLt_of_fast {D : IData} {q : Nat} {lr : IV} {p : FPiece} {a b K : QF}
    (h : hiLt (fieldUBF D q lr p a b) K = true) : hiLt (fieldUB D q lr p a b) K = true := by
  rwa [fieldUBF_eq] at h

/-- The `qlt ∧ hiLt` cell form through the fast evaluator. -/
theorem cell_of_fast {D : IData} {q : Nat} {lr : IV} {p : FPiece} {a b K : QF}
    (h : (qlt a b && hiLt (fieldUBF D q lr p a b) K) = true) :
    qlt a b = true ∧ hiLt ((fieldUB D q lr p) a b) K = true := by
  rw [fieldUBF_eq] at h
  simpa only [Bool.and_eq_true] using h

/-- A whole block through the fast evaluator. -/
theorem cellsOK_of_fast {D : IData} {q : Nat} {lr : IV} {p : FPiece} {K : QF} {l : List QF}
    (h : cellsOK (fieldUBF D q lr p) K l = true) : cellsOK (fieldUB D q lr p) K l = true := by
  have e : fieldUBF D q lr p = fieldUB D q lr p := by
    funext a b
    exact fieldUBF_eq D q lr p a b
  rwa [e] at h

end Li2Lean.V.EnergyCertI

end
