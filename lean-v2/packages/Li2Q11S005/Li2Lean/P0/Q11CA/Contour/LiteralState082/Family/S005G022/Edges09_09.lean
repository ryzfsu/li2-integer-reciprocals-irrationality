/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G022.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G022082F00U : Rat := ((1429294712742832731981 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082F00LogArgument : Rat := ((4483930561851147190701369886646356180184361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082F00AtanArgument : Rat := ((476431570914277577327 : Rat) / 520795031762500000000)
theorem q11EdgeS005G022082F00U_exact : q11EdgeS005G022082X + frequencyEdge 0 = q11EdgeS005G022082F00U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 2 + (1 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (1429294712742832731981 : Int) * 1802050350894318845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X + frequencyEdge 0) = N3.frac (1429294712742832731981) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082F00U = N3.frac (1429294712742832731981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1429294712742832731981 : Int) * 1802050350894318845000 = (1429294712742832731981 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X + frequencyEdge 0) = q11EdgeS005G022082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082F00LogArgument_exact : q11EdgeS005G022082F00U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082F00LogArgument := by
  have hBridge1 : q11EdgeS005G022082F00U = N3.frac (1429294712742832731981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1429294712742832731981 : Int) * (1429294712742832731981 : Int) * (3247385467158337676087497696522134025000000 : Int) = (2042883375874616735993713636646356180184361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00U * q11EdgeS005G022082F00U) = N3.frac (2042883375874616735993713636646356180184361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00U ^ 2) = (q11EdgeS005G022082F00U * q11EdgeS005G022082F00U) := pow_two q11EdgeS005G022082F00U
  have hBridge8 : (q11EdgeS005G022082F00U ^ 2) = N3.frac (2042883375874616735993713636646356180184361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2042883375874616735993713636646356180184361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (4483930561851147190701369886646356180184361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082F00U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082F00LogArgument = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4483930561851147190701369886646356180184361 : Int) * 3247385467158337676087497696522134025000000 = (4483930561851147190701369886646356180184361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082F00U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082F00AtanArgument_exact : q11EdgeS005G022082F00U / q11EdgeS005G022082Y = q11EdgeS005G022082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G022082F00U = N3.frac (1429294712742832731981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1429294712742832731981 : Int) * 360410070178863769 * (520795031762500000000 : Int) = (476431570914277577327 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00U / q11EdgeS005G022082Y) = N3.frac (476431570914277577327) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082F00AtanArgument = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (476431570914277577327 : Int) * 520795031762500000000 = (476431570914277577327 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F00U / q11EdgeS005G022082Y) = q11EdgeS005G022082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082F00LogK : Int := 1
def q11EdgeS005G022082F00LogDown : Rat := ((189773197575 : Rat) / 274877906944)
def q11EdgeS005G022082F00LogUp : Rat := ((759092790301 : Rat) / 1099511627776)
def q11EdgeS005G022082F00LogY : Rat := ((-85104709369 : Rat) / 464651104519)
theorem q11EdgeS005G022082F00LogK_exact : logRed q11EdgeS005G022082F00LogArgument = q11EdgeS005G022082F00LogK := by
  have hBridge1 : q11EdgeS005G022082F00LogArgument = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-220028925663305043293834400770123686870759 : Int) * 4483930561851147190701369886646356180184361 + (303811923238142276242691001367695737862712 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082F00LogArgument.num = (4483930561851147190701369886646356180184361 : Int) ∧ q11EdgeS005G022082F00LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (-220028925663305043293834400770123686870759) (303811923238142276242691001367695737862712) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4483930561851147190701369886646356180184361 := by decide +kernel
  have hInt6 : (4483930561851147190701369886646356180184361 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4483930561851147190701369886646356180184361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4483930561851147190701369886646356180184361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (4483930561851147190701369886646356180184361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F00LogArgument / pow2z (0 : Int)) = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3247385467158337676087497696522134025000000 < (4483930561851147190701369886646356180184361 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082F00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 141 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082F00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4483930561851147190701369886646356180184361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G022082F00LogArgument (0) he hBridge42
theorem q11EdgeS005G022082F00LogDown_exact : rdn (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK) = q11EdgeS005G022082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogArgument = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6494770934316675352174995393044268050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4483930561851147190701369886646356180184361 : Int) * 1 * (6494770934316675352174995393044268050000000 : Int) = (4483930561851147190701369886646356180184361 : Int) * 3247385467158337676087497696522134025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK) = N3.frac (4483930561851147190701369886646356180184361) (6494770934316675352174995393044268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6494770934316675352174995393044268050000000 : Nat) := by decide +kernel
  have hInt17 : (759092790300 : Int) * 6494770934316675352174995393044268050000000 ≤ (4483930561851147190701369886646356180184361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4483930561851147190701369886646356180184361 : Int) * 1099511627776 < ((759092790300 : Int)+1) * 6494770934316675352174995393044268050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK)) = N3.frac (759092790300) 1099511627776 := root129_rdn_cert (759092790300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F00LogDown = N3.frac (189773197575) (274877906944) := by simp only [q11EdgeS005G022082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (759092790300 : Int) * 274877906944 = (189773197575 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK)) = q11EdgeS005G022082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F00LogUp_exact : rup (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK) = q11EdgeS005G022082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogArgument = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6494770934316675352174995393044268050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4483930561851147190701369886646356180184361 : Int) * 1 * (6494770934316675352174995393044268050000000 : Int) = (4483930561851147190701369886646356180184361 : Int) * 3247385467158337676087497696522134025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK) = N3.frac (4483930561851147190701369886646356180184361) (6494770934316675352174995393044268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6494770934316675352174995393044268050000000 : Nat) := by decide +kernel
  have hInt17 : ((759092790301 : Int)-1) * 6494770934316675352174995393044268050000000 < (4483930561851147190701369886646356180184361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4483930561851147190701369886646356180184361 : Int) * 1099511627776 ≤ (759092790301 : Int) * 6494770934316675352174995393044268050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK)) = N3.frac (759092790301) 1099511627776 := root129_rup_cert (759092790301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F00LogUp = N3.frac (759092790301) (1099511627776) := by simp only [q11EdgeS005G022082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (759092790301 : Int) * 1099511627776 = (759092790301 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082F00LogArgument / pow2z q11EdgeS005G022082F00LogK)) = q11EdgeS005G022082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F00LogY_exact : logCoordinate q11EdgeS005G022082F00LogDown = q11EdgeS005G022082F00LogY := by
  have hBridge1 : q11EdgeS005G022082F00LogDown = N3.frac (189773197575) (274877906944) := by simp only [q11EdgeS005G022082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((189773197575 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-85104709369 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082F00LogDown - (1 : Rat)) = N3.frac (-85104709369) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((189773197575 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (464651104519 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F00LogDown + (1 : Rat)) = N3.frac (464651104519) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-85104709369 : Int) * 274877906944 * (464651104519 : Int) = (-85104709369 : Int) * 274877906944 * (464651104519 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082F00LogDown - (1 : Rat)) / (q11EdgeS005G022082F00LogDown + (1 : Rat))) = N3.frac (-85104709369) (464651104519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082F00LogDown = ((q11EdgeS005G022082F00LogDown - (1 : Rat)) / (q11EdgeS005G022082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082F00LogDown = N3.frac (-85104709369) (464651104519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-85104709369 : Int) * 464651104519 = (-85104709369 : Int) * 464651104519 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082F00LogDown = q11EdgeS005G022082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082F00LogH0 : Rat := ((234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244 : Rat) / 232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495)
def q11EdgeS005G022082F00LogH1 : Rat := ((365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309 : Rat) / 1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295)
def q11EdgeS005G022082F00LogH2 : Rat := ((1020829699659326354677475025647245601190830027578657506503670793512447904 : Rat) / 4981579230239740818928793386573422073752923673830952865889770230640096095)
def q11EdgeS005G022082F00LogH3 : Rat := ((676915405549220375090843633843257111351386537017 : Rat) / 4614695930662179499683813806903569916993504539779)
def q11EdgeS005G022082F00LogH4 : Rat := ((2440092442249030891838420 : Rat) / 21374164244141939559914739)
def q11EdgeS005G022082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F00LogP1 : Rat := ((7242811556781956378161 : Rat) / 215900648930726662221361)
def q11EdgeS005G022082F00LogP2 : Rat := ((52458319247054266520676249434378668837741921 : Rat) / 46613090208708883835190038453571413302964692321)
def q11EdgeS005G022082F00LogP3 : Rat := ((379945720891921977837897883154786685366054443088196183926798587281 : Rat) / 10063796424726749129149077548633175906571562977436268415938929758868881)
def q11EdgeS005G022082F00LogP4 : Rat := ((2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241 : Rat) / 2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041)
def q11EdgeS005G022082F00LogP5 : Rat := ((19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801 : Rat) / 469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801)
def q11EdgeS005G022082F00LogP6 : Rat := ((144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961 : Rat) / 101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161)
theorem q11EdgeS005G022082F00LogH6_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 6 0 = q11EdgeS005G022082F00LogH6 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082F00LogH5_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 5 1 = q11EdgeS005G022082F00LogH5 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7242811556781956378161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 215900648930726662221361 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH6)) = q11EdgeS005G022082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 5 0 q11EdgeS005G022082F00LogH6 q11EdgeS005G022082F00LogH5 q11EdgeS005G022082F00LogH6_exact hBridge32
theorem q11EdgeS005G022082F00LogH4_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 4 2 = q11EdgeS005G022082F00LogH4 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH4 = N3.frac (2440092442249030891838420) (21374164244141939559914739) := by simp only [q11EdgeS005G022082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2374907138237993284434971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7242811556781956378161 : Int) * (1 : Int) * (2374907138237993284434971 : Int) = (7242811556781956378161 : Int) * 215900648930726662221361 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH5) = N3.frac (7242811556781956378161) (2374907138237993284434971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2374907138237993284434971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21374164244141939559914739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2374907138237993284434971 + (7242811556781956378161 : Int) * 9) * (21374164244141939559914739 : Int) = (2440092442249030891838420 : Int) * 9 * 2374907138237993284434971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH5)) = N3.frac (2440092442249030891838420) (21374164244141939559914739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21374164244141939559914739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21374164244141939559914739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2440092442249030891838420 : Int) * 21374164244141939559914739 = (2440092442249030891838420 : Int) * 21374164244141939559914739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH5)) = q11EdgeS005G022082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 4 1 q11EdgeS005G022082F00LogH5 q11EdgeS005G022082F00LogH4 q11EdgeS005G022082F00LogH5_exact hBridge32
theorem q11EdgeS005G022082F00LogH3_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 3 3 = q11EdgeS005G022082F00LogH3 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH3 = N3.frac (676915405549220375090843633843257111351386537017) (4614695930662179499683813806903569916993504539779) := by simp only [q11EdgeS005G022082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F00LogH4 = N3.frac (2440092442249030891838420) (21374164244141939559914739) := by simp only [q11EdgeS005G022082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21374164244141939559914739 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4614695930662179499683813806903569916993504539779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7242811556781956378161 : Int) * (2440092442249030891838420 : Int) * (4614695930662179499683813806903569916993504539779 : Int) = (17673129740337589421727375714175694638028745620 : Int) * 215900648930726662221361 * 21374164244141939559914739 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH4) = N3.frac (17673129740337589421727375714175694638028745620) (4614695930662179499683813806903569916993504539779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4614695930662179499683813806903569916993504539779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4614695930662179499683813806903569916993504539779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4614695930662179499683813806903569916993504539779 + (17673129740337589421727375714175694638028745620 : Int) * 7) * (4614695930662179499683813806903569916993504539779 : Int) = (676915405549220375090843633843257111351386537017 : Int) * 7 * 4614695930662179499683813806903569916993504539779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH4)) = N3.frac (676915405549220375090843633843257111351386537017) (4614695930662179499683813806903569916993504539779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4614695930662179499683813806903569916993504539779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4614695930662179499683813806903569916993504539779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (676915405549220375090843633843257111351386537017 : Int) * 4614695930662179499683813806903569916993504539779 = (676915405549220375090843633843257111351386537017 : Int) * 4614695930662179499683813806903569916993504539779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH4)) = q11EdgeS005G022082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 3 2 q11EdgeS005G022082F00LogH4 q11EdgeS005G022082F00LogH3 q11EdgeS005G022082F00LogH4_exact hBridge32
theorem q11EdgeS005G022082F00LogH2_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 2 4 = q11EdgeS005G022082F00LogH2 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH2 = N3.frac (1020829699659326354677475025647245601190830027578657506503670793512447904) (4981579230239740818928793386573422073752923673830952865889770230640096095) := by simp only [q11EdgeS005G022082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F00LogH3 = N3.frac (676915405549220375090843633843257111351386537017) (4614695930662179499683813806903569916993504539779) := by simp only [q11EdgeS005G022082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4614695930662179499683813806903569916993504539779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (996315846047948163785758677314684414750584734766190573177954046128019219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7242811556781956378161 : Int) * (676915405549220375090843633843257111351386537017 : Int) * (996315846047948163785758677314684414750584734766190573177954046128019219 : Int) = (4902770722275638178343269666512237288049058562493386665143349476885737 : Int) * 215900648930726662221361 * 4614695930662179499683813806903569916993504539779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH3) = N3.frac (4902770722275638178343269666512237288049058562493386665143349476885737) (996315846047948163785758677314684414750584734766190573177954046128019219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (996315846047948163785758677314684414750584734766190573177954046128019219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4981579230239740818928793386573422073752923673830952865889770230640096095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 996315846047948163785758677314684414750584734766190573177954046128019219 + (4902770722275638178343269666512237288049058562493386665143349476885737 : Int) * 5) * (4981579230239740818928793386573422073752923673830952865889770230640096095 : Int) = (1020829699659326354677475025647245601190830027578657506503670793512447904 : Int) * 5 * 996315846047948163785758677314684414750584734766190573177954046128019219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH3)) = N3.frac (1020829699659326354677475025647245601190830027578657506503670793512447904) (4981579230239740818928793386573422073752923673830952865889770230640096095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4981579230239740818928793386573422073752923673830952865889770230640096095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4981579230239740818928793386573422073752923673830952865889770230640096095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1020829699659326354677475025647245601190830027578657506503670793512447904 : Int) * 4981579230239740818928793386573422073752923673830952865889770230640096095 = (1020829699659326354677475025647245601190830027578657506503670793512447904 : Int) * 4981579230239740818928793386573422073752923673830952865889770230640096095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH3)) = q11EdgeS005G022082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 2 3 q11EdgeS005G022082F00LogH3 q11EdgeS005G022082F00LogH2 q11EdgeS005G022082F00LogH3_exact hBridge32
theorem q11EdgeS005G022082F00LogH1_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 1 5 = q11EdgeS005G022082F00LogH1 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH1 = N3.frac (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309) (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295) := by simp only [q11EdgeS005G022082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F00LogH2 = N3.frac (1020829699659326354677475025647245601190830027578657506503670793512447904) (4981579230239740818928793386573422073752923673830952865889770230640096095) := by simp only [q11EdgeS005G022082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4981579230239740818928793386573422073752923673830952865889770230640096095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7242811556781956378161 : Int) * (1020829699659326354677475025647245601190830027578657506503670793512447904 : Int) * (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) = (7393677146198822479498159020527960092218761840091319764041702747999933224885649282681035824544 : Int) * 215900648930726662221361 * 4981579230239740818928793386573422073752923673830952865889770230640096095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH2) = N3.frac (7393677146198822479498159020527960092218761840091319764041702747999933224885649282681035824544) (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 + (7393677146198822479498159020527960092218761840091319764041702747999933224885649282681035824544 : Int) * 3) * (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) = (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309 : Int) * 3 * 1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH2)) = N3.frac (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309) (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309 : Int) * 1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 = (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309 : Int) * 1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH2)) = q11EdgeS005G022082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 1 4 q11EdgeS005G022082F00LogH2 q11EdgeS005G022082F00LogH1 q11EdgeS005G022082F00LogH2_exact hBridge32
theorem q11EdgeS005G022082F00LogH0_exact : hsum (q11EdgeS005G022082F00LogY ^ 2) 0 6 = q11EdgeS005G022082F00LogH0 := by
  have hBridge1 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge8 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F00LogH0 = N3.frac (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244) (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495) := by simp only [q11EdgeS005G022082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F00LogH1 = N3.frac (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309) (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295) := by simp only [q11EdgeS005G022082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7242811556781956378161 : Int) * (365902406649062105049854142404247252456489892020457690949554682707373021808092899243783436386309 : Int) * (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) = (2650162179532157971680463546952290077108862287397375398621934339499325537399970210908276725311440497098084727686997749 : Int) * 215900648930726662221361 * 1075526188508589847711067950151157877092813390541099113556538939878119265749621749883307201685295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH1) = N3.frac (2650162179532157971680463546952290077108862287397375398621934339499325537399970210908276725311440497098084727686997749) (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 + (2650162179532157971680463546952290077108862287397375398621934339499325537399970210908276725311440497098084727686997749 : Int) * 1) * (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) = (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244 : Int) * 1 * 232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH1)) = N3.frac (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244) (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244 : Int) * 232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 = (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244 : Int) * 232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F00LogY ^ 2) * q11EdgeS005G022082F00LogH1)) = q11EdgeS005G022082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 0 5 q11EdgeS005G022082F00LogH1 q11EdgeS005G022082F00LogH0 q11EdgeS005G022082F00LogH1_exact hBridge32
theorem q11EdgeS005G022082F00LogP0_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F00LogP0 := by
  have hBridge1 : q11EdgeS005G022082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082F00LogP1_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F00LogP1 := by
  have hBridge1 : q11EdgeS005G022082F00LogP1 = N3.frac (7242811556781956378161) (215900648930726662221361) := by simp only [q11EdgeS005G022082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge10 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7242811556781956378161 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 1 * 215900648930726662221361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogP0 * (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7242811556781956378161 : Int) * 215900648930726662221361 = (7242811556781956378161 : Int) * 215900648930726662221361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F00LogP0 * (q11EdgeS005G022082F00LogY ^ 2)) = q11EdgeS005G022082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 0 q11EdgeS005G022082F00LogP0 q11EdgeS005G022082F00LogP1 q11EdgeS005G022082F00LogP0_exact hBridge19
theorem q11EdgeS005G022082F00LogP2_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F00LogP2 := by
  have hBridge1 : q11EdgeS005G022082F00LogP2 = N3.frac (52458319247054266520676249434378668837741921) (46613090208708883835190038453571413302964692321) := by simp only [q11EdgeS005G022082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F00LogP1 = N3.frac (7242811556781956378161) (215900648930726662221361) := by simp only [q11EdgeS005G022082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge10 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge9.trans hBridge8
  have hInt11 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46613090208708883835190038453571413302964692321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7242811556781956378161 : Int) * (7242811556781956378161 : Int) * (46613090208708883835190038453571413302964692321 : Int) = (52458319247054266520676249434378668837741921 : Int) * 215900648930726662221361 * 215900648930726662221361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogP1 * (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (52458319247054266520676249434378668837741921) (46613090208708883835190038453571413302964692321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46613090208708883835190038453571413302964692321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46613090208708883835190038453571413302964692321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52458319247054266520676249434378668837741921 : Int) * 46613090208708883835190038453571413302964692321 = (52458319247054266520676249434378668837741921 : Int) * 46613090208708883835190038453571413302964692321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F00LogP1 * (q11EdgeS005G022082F00LogY ^ 2)) = q11EdgeS005G022082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 1 q11EdgeS005G022082F00LogP1 q11EdgeS005G022082F00LogP2 q11EdgeS005G022082F00LogP1_exact hBridge19
theorem q11EdgeS005G022082F00LogP3_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F00LogP3 := by
  have hBridge1 : q11EdgeS005G022082F00LogP3 = N3.frac (379945720891921977837897883154786685366054443088196183926798587281) (10063796424726749129149077548633175906571562977436268415938929758868881) := by simp only [q11EdgeS005G022082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F00LogP2 = N3.frac (52458319247054266520676249434378668837741921) (46613090208708883835190038453571413302964692321) := by simp only [q11EdgeS005G022082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge10 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge9.trans hBridge8
  have hInt11 : (46613090208708883835190038453571413302964692321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10063796424726749129149077548633175906571562977436268415938929758868881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (52458319247054266520676249434378668837741921 : Int) * (7242811556781956378161 : Int) * (10063796424726749129149077548633175906571562977436268415938929758868881 : Int) = (379945720891921977837897883154786685366054443088196183926798587281 : Int) * 46613090208708883835190038453571413302964692321 * 215900648930726662221361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogP2 * (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (379945720891921977837897883154786685366054443088196183926798587281) (10063796424726749129149077548633175906571562977436268415938929758868881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10063796424726749129149077548633175906571562977436268415938929758868881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10063796424726749129149077548633175906571562977436268415938929758868881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (379945720891921977837897883154786685366054443088196183926798587281 : Int) * 10063796424726749129149077548633175906571562977436268415938929758868881 = (379945720891921977837897883154786685366054443088196183926798587281 : Int) * 10063796424726749129149077548633175906571562977436268415938929758868881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F00LogP2 * (q11EdgeS005G022082F00LogY ^ 2)) = q11EdgeS005G022082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 2 q11EdgeS005G022082F00LogP2 q11EdgeS005G022082F00LogP3 q11EdgeS005G022082F00LogP2_exact hBridge19
theorem q11EdgeS005G022082F00LogP4_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F00LogP4 := by
  have hBridge1 : q11EdgeS005G022082F00LogP4 = N3.frac (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241) (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041) := by simp only [q11EdgeS005G022082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F00LogP3 = N3.frac (379945720891921977837897883154786685366054443088196183926798587281) (10063796424726749129149077548633175906571562977436268415938929758868881) := by simp only [q11EdgeS005G022082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge10 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge9.trans hBridge8
  have hInt11 : (10063796424726749129149077548633175906571562977436268415938929758868881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (379945720891921977837897883154786685366054443088196183926798587281 : Int) * (7242811556781956378161 : Int) * (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 : Int) = (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241 : Int) * 10063796424726749129149077548633175906571562977436268415938929758868881 * 215900648930726662221361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogP3 * (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241) (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241 : Int) * 2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 = (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241 : Int) * 2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F00LogP3 * (q11EdgeS005G022082F00LogY ^ 2)) = q11EdgeS005G022082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 3 q11EdgeS005G022082F00LogP3 q11EdgeS005G022082F00LogP4 q11EdgeS005G022082F00LogP3_exact hBridge19
theorem q11EdgeS005G022082F00LogP5_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F00LogP5 := by
  have hBridge1 : q11EdgeS005G022082F00LogP5 = N3.frac (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801) (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801) := by simp only [q11EdgeS005G022082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F00LogP4 = N3.frac (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241) (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041) := by simp only [q11EdgeS005G022082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge10 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge9.trans hBridge8
  have hInt11 : (2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2751875258225864107941120183173745079761680979563717840952106053917322245293982200770241 : Int) * (7242811556781956378161 : Int) * (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 : Int) = (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801 : Int) * 2172780178805232015577915050810419953722855334426462855669775636117412658080043939158196367041 * 215900648930726662221361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogP4 * (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801) (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801 : Int) * 469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 = (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801 : Int) * 469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F00LogP4 * (q11EdgeS005G022082F00LogY ^ 2)) = q11EdgeS005G022082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 4 q11EdgeS005G022082F00LogP4 q11EdgeS005G022082F00LogP5 q11EdgeS005G022082F00LogP4_exact hBridge19
theorem q11EdgeS005G022082F00LogP6_exact : (q11EdgeS005G022082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F00LogP6 := by
  have hBridge1 : q11EdgeS005G022082F00LogP6 = N3.frac (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961) (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161) := by simp only [q11EdgeS005G022082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F00LogP5 = N3.frac (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801) (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801) := by simp only [q11EdgeS005G022082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge10 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge9.trans hBridge8
  have hInt11 : (469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19931313923100619029154739950615841116571803321526233536584051230684588120577471990066612364108093596871106801 : Int) * (7242811556781956378161 : Int) * (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 : Int) = (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961 : Int) * 469104650587869901513743489113792433521579891022043028782715471660855893249287250250700377866693543620594253146562801 * 215900648930726662221361 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F00LogP5 * (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961) (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961 : Int) * 101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 = (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961 : Int) * 101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F00LogP5 * (q11EdgeS005G022082F00LogY ^ 2)) = q11EdgeS005G022082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00LogY ^ 2) 5 q11EdgeS005G022082F00LogP5 q11EdgeS005G022082F00LogP6 q11EdgeS005G022082F00LogP5_exact hBridge19
def q11EdgeS005G022082F00LogPositive : QI := ⟨((44344653309 : Rat) / 137438953472), ((354757227663 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082F00LogPositive_exact : logPos q11EdgeS005G022082F00LogArgument q11EdgeS005G022082F00LogK = q11EdgeS005G022082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082F00LogArgument q11EdgeS005G022082F00LogK q11EdgeS005G022082F00LogDown q11EdgeS005G022082F00LogUp q11EdgeS005G022082F00LogY q11EdgeS005G022082F00LogH0 q11EdgeS005G022082F00LogP6 q11EdgeS005G022082F00LogPositive
    q11EdgeS005G022082F00LogDown_exact q11EdgeS005G022082F00LogUp_exact q11EdgeS005G022082F00LogY_exact q11EdgeS005G022082F00LogH0_exact q11EdgeS005G022082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F00LogDown = N3.frac (189773197575) (274877906944) := by simp only [q11EdgeS005G022082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F00LogUp = N3.frac (759092790301) (1099511627776) := by simp only [q11EdgeS005G022082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F00LogY = N3.frac (-85104709369) (464651104519) := by simp only [q11EdgeS005G022082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082F00LogH0 = N3.frac (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244) (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495) := by simp only [q11EdgeS005G022082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F00LogP6 = N3.frac (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961) (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161) := by simp only [q11EdgeS005G022082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (189773197575 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (464651104519 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-85104709369 : Int) * 1 < (0 : Int) * 464651104519 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082F00LogY) = N3.frac (85104709369) (464651104519) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-85104709369) (464651104519))
  have hInt18 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-85104709369 : Int) * (234856964220527759220983490658279544670290908343308674646066092811622992695797159085004963769324744589292240035235584244 : Int) * (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) = (-19987433683273646572298609818820007142722760683240302031610033767898554858573827051705205407510757145651871357605710716532535582036 : Int) * 464651104519 * 232206802040995601249303027111327254593182046055911299247444158472123667158397188874096687044013304092194155307548586495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0) = N3.frac (-19987433683273646572298609818820007142722760683240302031610033767898554858573827051705205407510757145651871357605710716532535582036) (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-19987433683273646572298609818820007142722760683240302031610033767898554858573827051705205407510757145651871357605710716532535582036 : Int) * (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) = (-39974867366547293144597219637640014285445521366480604063220067535797109717147654103410410815021514291303742715211421433065071164072 : Int) * 1 * 107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) = N3.frac (-39974867366547293144597219637640014285445521366480604063220067535797109717147654103410410815021514291303742715211421433065071164072) (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47059863158644667019462910754990122143637661346561680690442794165538411469154648155169774281902047231563219676695427320278095988356191691295950345475559 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (85104709369 : Int) * (144358750824082276902413123553710199872775575321896501337922798361913475423121430758249583193696493109916364440908718232057374972961 : Int) * (47059863158644667019462910754990122143637661346561680690442794165538411469154648155169774281902047231563219676695427320278095988356191691295950345475559 : Int) = (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * 464651104519 * 101279998478342898350679365890385426150903162761543636012111244387041584716174623976520551725812494541854214575315180905476805018876550192161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) = N3.frac (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609) (47059863158644667019462910754990122143637661346561680690442794165538411469154648155169774281902047231563219676695427320278095988356191691295950345475559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (464651104519 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-85104709369 : Int) * (-85104709369 : Int) * (215900648930726662221361 : Int) = (7242811556781956378161 : Int) * 464651104519 * 464651104519 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) = N3.frac (7242811556781956378161) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082F00LogY ^ 2) = (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogY) := pow_two q11EdgeS005G022082F00LogY
  have hBridge39 : (q11EdgeS005G022082F00LogY ^ 2) = N3.frac (7242811556781956378161) (215900648930726662221361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 215900648930726662221361 - (7242811556781956378161 : Int) * 1) * (215900648930726662221361 : Int) = (208657837373944705843200 : Int) * 1 * 215900648930726662221361 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2)) = N3.frac (208657837373944705843200) (215900648930726662221361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (47059863158644667019462910754990122143637661346561680690442794165538411469154648155169774281902047231563219676695427320278095988356191691295950345475559 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (215900648930726662221361 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (45481147566847757163089225607660684571094607972687180673204121864080319162179248356276325421819264338392127360503387421121123286890069293468536851660800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (208657837373944705843200 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * 215900648930726662221361 * (45481147566847757163089225607660684571094607972687180673204121864080319162179248356276325421819264338392127360503387421121123286890069293468536851660800 : Int) = (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * 47059863158644667019462910754990122143637661346561680690442794165538411469154648155169774281902047231563219676695427320278095988356191691295950345475559 * (208657837373944705843200 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))) = N3.frac (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609) (45481147566847757163089225607660684571094607972687180673204121864080319162179248356276325421819264338392127360503387421121123286890069293468536851660800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (45481147566847757163089225607660684571094607972687180673204121864080319162179248356276325421819264338392127360503387421121123286890069293468536851660800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * (22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 : Int) = (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * 1 * 45481147566847757163089225607660684571094607972687180673204121864080319162179248356276325421819264338392127360503387421121123286890069293468536851660800 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2)))) = N3.frac (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609) (22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G022082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G022082F00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((759092790301 : Int) * 274877906944 - (189773197575 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082F00LogUp - q11EdgeS005G022082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (759092790300 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (189773197575 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (759092790300 : Int) = (1 : Int) * 1099511627776 * (189773197575 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F00LogUp - q11EdgeS005G022082F00LogDown) / q11EdgeS005G022082F00LogDown) = N3.frac (1) (759092790300) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-39974867366547293144597219637640014285445521366480604063220067535797109717147654103410410815021514291303742715211421433065071164072 : Int) * 22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 - (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * 107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905) * (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) = (-278035646205892926755963465349530344548464525929904330824427106748388028463831221420690181446202299424399753487544297178198810007812677297473659376446777 : Int) * 107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 * 22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) = N3.frac (-278035646205892926755963465349530344548464525929904330824427106748388028463831221420690181446202299424399753487544297178198810007812677297473659376446777) (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-278035646205892926755963465349530344548464525929904330824427106748388028463831221420690181446202299424399753487544297178198810007812677297473659376446777 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200) * (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 : Int) = (4618243897816928422413604725022926697463514058562969273550880726354057433423804321605981625899680957876339028556169347341561641844542874409137521930459320796476665963 : Int) * 750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogK : Rat) * L2.lo)) = N3.frac (4618243897816928422413604725022926697463514058562969273550880726354057433423804321605981625899680957876339028556169347341561641844542874409137521930459320796476665963) (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-39974867366547293144597219637640014285445521366480604063220067535797109717147654103410410815021514291303742715211421433065071164072 : Int) * 22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 + (12285609533755411421923650454809995021823466113131770368261839412749835604609473667476288076864926878913943167640622639397554396006900138371609 : Int) * 107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905) * (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) = (-278035645395042697528106311502569414531004854489555567357730262443106627222342071516464919392767286351314579479224048113917715807574087161018250243920583 : Int) * 107895147045173389638909147826208410822789953706719512824417261721846733416709979936053683663399458912968636869848676853158956870905 * 22740573783423878581544612803830342285547303986343590336602060932040159581089624178138162710909632169196063680251693710560561643445034646734268425830400 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) = N3.frac (-278035645395042697528106311502569414531004854489555567357730262443106627222342071516464919392767286351314579479224048113917715807574087161018250243920583) (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (759092790300 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-278035645395042697528106311502569414531004854489555567357730262443106627222342071516464919392767286351314579479224048113917715807574087161018250243920583 : Int) * 759092790300 + (1 : Int) * 750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200) * (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) = (-278035645394054097788466565917185777114410092641739001378748471972651321133055235529799960024783997300360701829698083301907689406393948677711559110218439 : Int) * 750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 * 759092790300 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogUp - q11EdgeS005G022082F00LogDown) / q11EdgeS005G022082F00LogDown)) = N3.frac (-278035645394054097788466565917185777114410092641739001378748471972651321133055235529799960024783997300360701829698083301907689406393948677711559110218439) (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-278035645394054097788466565917185777114410092641739001378748471972651321133055235529799960024783997300360701829698083301907689406393948677711559110218439 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200) * (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 : Int) = (4618243913301525227380480533113090031876001193700369533352777695334580462977863424649491046057957701229564946893156494441525606361507491417548906521791263227778371477 : Int) * 750438934852987993190972222526401295423061031549338481107868010757325266175957597878559369460017861583470101448305892448498534233686143342230858052403200 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogUp - q11EdgeS005G022082F00LogDown) / q11EdgeS005G022082F00LogDown)) + ((q11EdgeS005G022082F00LogK : Rat) * L2.hi)) = N3.frac (4618243913301525227380480533113090031876001193700369533352777695334580462977863424649491046057957701229564946893156494441525606361507491417548906521791263227778371477) (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (354757226472 : Int) * 14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 ≤ (4618243897816928422413604725022926697463514058562969273550880726354057433423804321605981625899680957876339028556169347341561641844542874409137521930459320796476665963 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4618243897816928422413604725022926697463514058562969273550880726354057433423804321605981625899680957876339028556169347341561641844542874409137521930459320796476665963 : Int) * 1099511627776 < ((354757226472 : Int)+1) * 14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogK : Rat) * L2.lo))) = N3.frac (354757226472) 1099511627776 := root129_rdn_cert (354757226472 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((354757227663 : Int)-1) * 14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 < (4618243913301525227380480533113090031876001193700369533352777695334580462977863424649491046057957701229564946893156494441525606361507491417548906521791263227778371477 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4618243913301525227380480533113090031876001193700369533352777695334580462977863424649491046057957701229564946893156494441525606361507491417548906521791263227778371477 : Int) * 1099511627776 ≤ (354757227663 : Int) * 14313486764011154044932789278533960255109043723093766805798874106546883891600753743716418637466771346730615643468969201059313473390314928860299264000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogUp - q11EdgeS005G022082F00LogDown) / q11EdgeS005G022082F00LogDown)) + ((q11EdgeS005G022082F00LogK : Rat) * L2.hi))) = N3.frac (354757227663) 1099511627776 := root129_rup_cert (354757227663 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082F00LogPositive.lo = N3.frac (44344653309) (137438953472) := by simp only [q11EdgeS005G022082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082F00LogPositive.hi = N3.frac (354757227663) (1099511627776) := by simp only [q11EdgeS005G022082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (354757226472 : Int) * 137438953472 = (44344653309 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogK : Rat) * L2.lo))) = q11EdgeS005G022082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (354757227663 : Int) * 1099511627776 = (354757227663 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082F00LogY * q11EdgeS005G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F00LogY) * q11EdgeS005G022082F00LogP6) / ((1 : Rat) - (q11EdgeS005G022082F00LogY ^ 2))))) + ((q11EdgeS005G022082F00LogUp - q11EdgeS005G022082F00LogDown) / q11EdgeS005G022082F00LogDown)) + ((q11EdgeS005G022082F00LogK : Rat) * L2.hi))) = q11EdgeS005G022082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082F00LogValue : QI := ⟨((44344653309 : Rat) / 137438953472), ((354757227663 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082F00LogValue_exact : logI q11EdgeS005G022082F00LogArgument = q11EdgeS005G022082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082F00LogArgument q11EdgeS005G022082F00LogK q11EdgeS005G022082F00LogPositive q11EdgeS005G022082F00LogValue q11EdgeS005G022082F00LogK_exact q11EdgeS005G022082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F00LogArgument = N3.frac (4483930561851147190701369886646356180184361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (4483930561851147190701369886646356180184361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F00LogPositive.lo = N3.frac (44344653309) (137438953472) := by simp only [q11EdgeS005G022082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082F00LogPositive.hi = N3.frac (354757227663) (1099511627776) := by simp only [q11EdgeS005G022082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082F00LogValue.lo = N3.frac (44344653309) (137438953472) := by simp only [q11EdgeS005G022082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082F00LogValue.hi = N3.frac (354757227663) (1099511627776) := by simp only [q11EdgeS005G022082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (44344653309 : Int) * 137438953472 = (44344653309 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F00LogPositive.lo = q11EdgeS005G022082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (354757227663 : Int) * 1099511627776 = (354757227663 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082F00LogPositive.hi = q11EdgeS005G022082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082F00AtanMagnitude : Rat := ((476431570914277577327 : Rat) / 520795031762500000000)
def q11EdgeS005G022082F00AtanReduced : Rat := ((476431570914277577327 : Rat) / 520795031762500000000)
def q11EdgeS005G022082F00AtanRatio : Rat := ((343341188369610309308 : Rat) / 3512474839792832731981)
def q11EdgeS005G022082F00AtanDown : Rat := ((26869062849 : Rat) / 274877906944)
def q11EdgeS005G022082F00AtanUp : Rat := ((107476251397 : Rat) / 1099511627776)
def q11EdgeS005G022082F00AtanIndex : Nat := 3
theorem q11EdgeS005G022082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082F00AtanArgument = q11EdgeS005G022082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082F00AtanArgument = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 520795031762500000000 ≤ (476431570914277577327 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082F00AtanMagnitude = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (476431570914277577327 : Int) * 520795031762500000000 = (476431570914277577327 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F00AtanArgument = q11EdgeS005G022082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082F00AtanMagnitude = q11EdgeS005G022082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G022082F00AtanMagnitude = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (476431570914277577327 : Int) * 1 ≤ (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082F00AtanReduced = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (476431570914277577327 : Int) * 520795031762500000000 = (476431570914277577327 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F00AtanMagnitude = q11EdgeS005G022082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082F00AtanIndex_exact : atIdx q11EdgeS005G022082F00AtanReduced = q11EdgeS005G022082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G022082F00AtanReduced = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 520795031762500000000 ≤ (476431570914277577327 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 520795031762500000000 ≤ (476431570914277577327 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 520795031762500000000 ≤ (476431570914277577327 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G022082F00AtanIndex]
theorem q11EdgeS005G022082F00AtanRatio_exact : (q11EdgeS005G022082F00AtanReduced - (q11EdgeS005G022082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082F00AtanReduced * ((q11EdgeS005G022082F00AtanIndex : Rat) / 4)) = q11EdgeS005G022082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G022082F00AtanReduced = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G022082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G022082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((476431570914277577327 : Int) * 4 - (3 : Int) * 520795031762500000000) * (520795031762500000000 : Int) = (85835297092402577327 : Int) * 520795031762500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082F00AtanReduced - ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (85835297092402577327) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (476431570914277577327 : Int) * (3 : Int) * (2083180127050000000000 : Int) = (1429294712742832731981 : Int) * 520795031762500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F00AtanReduced * ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1429294712742832731981) (2083180127050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2083180127050000000000 + (1429294712742832731981 : Int) * 1) * (2083180127050000000000 : Int) = (3512474839792832731981 : Int) * 1 * 2083180127050000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082F00AtanReduced * ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3512474839792832731981) (2083180127050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2083180127050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3512474839792832731981 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3512474839792832731981 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (85835297092402577327 : Int) * 2083180127050000000000 * (3512474839792832731981 : Int) = (343341188369610309308 : Int) * 520795031762500000000 * (3512474839792832731981 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082F00AtanReduced - ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F00AtanReduced * ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (343341188369610309308) (3512474839792832731981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082F00AtanRatio = N3.frac (343341188369610309308) (3512474839792832731981) := by simp only [q11EdgeS005G022082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3512474839792832731981 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3512474839792832731981 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (343341188369610309308 : Int) * 3512474839792832731981 = (343341188369610309308 : Int) * 3512474839792832731981 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082F00AtanReduced - ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F00AtanReduced * ((q11EdgeS005G022082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082F00AtanDown_exact : rdn q11EdgeS005G022082F00AtanRatio = q11EdgeS005G022082F00AtanDown := by
  have hBridge1 : q11EdgeS005G022082F00AtanRatio = N3.frac (343341188369610309308) (3512474839792832731981) := by simp only [q11EdgeS005G022082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3512474839792832731981 : Nat) := by decide +kernel
  have hInt3 : (107476251396 : Int) * 3512474839792832731981 ≤ (343341188369610309308 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (343341188369610309308 : Int) * 1099511627776 < ((107476251396 : Int)+1) * 3512474839792832731981 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082F00AtanRatio) = N3.frac (107476251396) 1099511627776 := root129_rdn_cert (107476251396 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (107476251396 : Int) * 274877906944 = (26869062849 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082F00AtanRatio) = q11EdgeS005G022082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082F00AtanUp_exact : rup q11EdgeS005G022082F00AtanRatio = q11EdgeS005G022082F00AtanUp := by
  have hBridge1 : q11EdgeS005G022082F00AtanRatio = N3.frac (343341188369610309308) (3512474839792832731981) := by simp only [q11EdgeS005G022082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3512474839792832731981 : Nat) := by decide +kernel
  have hInt3 : ((107476251397 : Int)-1) * 3512474839792832731981 < (343341188369610309308 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (343341188369610309308 : Int) * 1099511627776 ≤ (107476251397 : Int) * 3512474839792832731981 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082F00AtanRatio) = N3.frac (107476251397) 1099511627776 := root129_rup_cert (107476251397 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F00AtanUp = N3.frac (107476251397) (1099511627776) := by simp only [q11EdgeS005G022082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (107476251397 : Int) * 1099511627776 = (107476251397 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082F00AtanRatio) = q11EdgeS005G022082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082F00AtanH0 : Rat := ((945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G022082F00AtanH1 : Rat := ((12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G022082F00AtanH2 : Rat := ((32989638530484406782424172889365039794573535983271710879590604283615837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G022082F00AtanH3 : Rat := ((62335852166839730429348345949030776931803579655 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G022082F00AtanH4 : Rat := ((824638982139605949639287 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G022082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F00AtanP1 : Rat := ((721946538383511996801 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G022082F00AtanP2 : Rat := ((521206804283935760890979501566290234233601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G022082F00AtanP3 : Rat := ((376283448134720053846838651211259643622605000024172327398710401 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G022082F00AtanP4 : Rat := ((271656532831872917031210753194497738879749221529114016901458502214548685959837427201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G022082F00AtanP5 : Rat := ((196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G022082F00AtanP6 : Rat := ((141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G022082F00AtanH6_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 6 0 = q11EdgeS005G022082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082F00AtanH5_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 5 1 = q11EdgeS005G022082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-721946538383511996801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH6)) = q11EdgeS005G022082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F00AtanDown ^ 2) 5 0 q11EdgeS005G022082F00AtanH6 q11EdgeS005G022082F00AtanH5 q11EdgeS005G022082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b2b4c17e02751fc : q11EdgeS005G022082F00AtanH4 = N3.frac (824638982139605949639287) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanH4_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 4 2 = q11EdgeS005G022082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH4 = N3.frac (824638982139605949639287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b2b4c17e02751fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-721946538383511996801 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-721946538383511996801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH5) = N3.frac (-721946538383511996801) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-721946538383511996801 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824638982139605949639287 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH5)) = N3.frac (824638982139605949639287) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824638982139605949639287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824638982139605949639287 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH5)) = q11EdgeS005G022082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F00AtanDown ^ 2) 4 1 q11EdgeS005G022082F00AtanH5 q11EdgeS005G022082F00AtanH4 q11EdgeS005G022082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af14ad3fa39a0ab0 : q11EdgeS005G022082F00AtanH3 = N3.frac (62335852166839730429348345949030776931803579655) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanH3_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 3 3 = q11EdgeS005G022082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH3 = N3.frac (62335852166839730429348345949030776931803579655) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af14ad3fa39a0ab0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F00AtanH4 = N3.frac (824638982139605949639287) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b2b4c17e02751fc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-721946538383511996801 : Int) * (824638982139605949639287 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-66149473174643476745176672392429867005324543 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH4) = N3.frac (-66149473174643476745176672392429867005324543) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-66149473174643476745176672392429867005324543 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62335852166839730429348345949030776931803579655 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH4)) = N3.frac (62335852166839730429348345949030776931803579655) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62335852166839730429348345949030776931803579655 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62335852166839730429348345949030776931803579655 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH4)) = q11EdgeS005G022082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F00AtanDown ^ 2) 3 2 q11EdgeS005G022082F00AtanH4 q11EdgeS005G022082F00AtanH3 q11EdgeS005G022082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e8ab50e8d49b43c : q11EdgeS005G022082F00AtanH2 = N3.frac (32989638530484406782424172889365039794573535983271710879590604283615837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanH2_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 2 4 = q11EdgeS005G022082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH2 = N3.frac (32989638530484406782424172889365039794573535983271710879590604283615837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1e8ab50e8d49b43c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F00AtanH3 = N3.frac (62335852166839730429348345949030776931803579655) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_af14ad3fa39a0ab0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-721946538383511996801 : Int) * (62335852166839730429348345949030776931803579655 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-45003152689036288921117939568629039069485189059654883425808708683655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH3) = N3.frac (-45003152689036288921117939568629039069485189059654883425808708683655) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-45003152689036288921117939568629039069485189059654883425808708683655 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32989638530484406782424172889365039794573535983271710879590604283615837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH3)) = N3.frac (32989638530484406782424172889365039794573535983271710879590604283615837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32989638530484406782424172889365039794573535983271710879590604283615837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32989638530484406782424172889365039794573535983271710879590604283615837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH3)) = q11EdgeS005G022082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F00AtanDown ^ 2) 2 3 q11EdgeS005G022082F00AtanH3 q11EdgeS005G022082F00AtanH2 q11EdgeS005G022082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34b5fe119c21ec54 : q11EdgeS005G022082F00AtanH1 = N3.frac (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanH1_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 1 5 = q11EdgeS005G022082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH1 = N3.frac (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34b5fe119c21ec54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F00AtanH2 = N3.frac (32989638530484406782424172889365039794573535983271710879590604283615837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1e8ab50e8d49b43c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-721946538383511996801 : Int) * (32989638530484406782424172889365039794573535983271710879590604283615837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-23816755339606547086124133019911989594095831558159161212033130392251772370330039776256937437 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH2) = N3.frac (-23816755339606547086124133019911989594095831558159161212033130392251772370330039776256937437) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-23816755339606547086124133019911989594095831558159161212033130392251772370330039776256937437 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH2)) = N3.frac (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH2)) = q11EdgeS005G022082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F00AtanDown ^ 2) 1 4 q11EdgeS005G022082F00AtanH2 q11EdgeS005G022082F00AtanH1 q11EdgeS005G022082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5212f7d1daa9f04e : q11EdgeS005G022082F00AtanH0 = N3.frac (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanH0_exact : hsum (-q11EdgeS005G022082F00AtanDown ^ 2) 0 6 = q11EdgeS005G022082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge8 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (-721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F00AtanH0 = N3.frac (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5212f7d1daa9f04e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F00AtanH1 = N3.frac (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34b5fe119c21ec54
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-721946538383511996801 : Int) * (12476691348201614650155253041542033503294757810307689820282525776846233489431163990760957023849 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3002501376437889678369409370222872469268291955907570453612534723223930372226847056769253513556330509482692056235683 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH1) = N3.frac (-3002501376437889678369409370222872469268291955907570453612534723223930372226847056769253513556330509482692056235683) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3002501376437889678369409370222872469268291955907570453612534723223930372226847056769253513556330509482692056235683 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH1)) = N3.frac (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F00AtanDown ^ 2)) * q11EdgeS005G022082F00AtanH1)) = q11EdgeS005G022082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F00AtanDown ^ 2) 0 5 q11EdgeS005G022082F00AtanH1 q11EdgeS005G022082F00AtanH0 q11EdgeS005G022082F00AtanH1_exact hBridge33
theorem q11EdgeS005G022082F00AtanP0_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bde7bc840e8cf066 : q11EdgeS005G022082F00AtanP1 = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanP1_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP1 = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bde7bc840e8cf066
  have hBridge2 : q11EdgeS005G022082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge10 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (721946538383511996801 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F00AtanP0 * (q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (721946538383511996801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (721946538383511996801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F00AtanP0 * (q11EdgeS005G022082F00AtanDown ^ 2)) = q11EdgeS005G022082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00AtanDown ^ 2) 0 q11EdgeS005G022082F00AtanP0 q11EdgeS005G022082F00AtanP1 q11EdgeS005G022082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a3ee480ef09bf64f : q11EdgeS005G022082F00AtanP2 = N3.frac (521206804283935760890979501566290234233601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanP2_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP2 = N3.frac (521206804283935760890979501566290234233601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a3ee480ef09bf64f
  have hBridge2 : q11EdgeS005G022082F00AtanP1 = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bde7bc840e8cf066
  have hBridge3 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge10 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (721946538383511996801 : Int) * (721946538383511996801 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (521206804283935760890979501566290234233601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F00AtanP1 * (q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (521206804283935760890979501566290234233601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521206804283935760890979501566290234233601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (521206804283935760890979501566290234233601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F00AtanP1 * (q11EdgeS005G022082F00AtanDown ^ 2)) = q11EdgeS005G022082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00AtanDown ^ 2) 1 q11EdgeS005G022082F00AtanP1 q11EdgeS005G022082F00AtanP2 q11EdgeS005G022082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_abf14e9c42ec801c : q11EdgeS005G022082F00AtanP3 = N3.frac (376283448134720053846838651211259643622605000024172327398710401) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanP3_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP3 = N3.frac (376283448134720053846838651211259643622605000024172327398710401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_abf14e9c42ec801c
  have hBridge2 : q11EdgeS005G022082F00AtanP2 = N3.frac (521206804283935760890979501566290234233601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a3ee480ef09bf64f
  have hBridge3 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge10 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521206804283935760890979501566290234233601 : Int) * (721946538383511996801 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (376283448134720053846838651211259643622605000024172327398710401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F00AtanP2 * (q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (376283448134720053846838651211259643622605000024172327398710401) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (376283448134720053846838651211259643622605000024172327398710401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (376283448134720053846838651211259643622605000024172327398710401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F00AtanP2 * (q11EdgeS005G022082F00AtanDown ^ 2)) = q11EdgeS005G022082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00AtanDown ^ 2) 2 q11EdgeS005G022082F00AtanP2 q11EdgeS005G022082F00AtanP3 q11EdgeS005G022082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_366eebe7cd514e3a : q11EdgeS005G022082F00AtanP4 = N3.frac (271656532831872917031210753194497738879749221529114016901458502214548685959837427201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanP4_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP4 = N3.frac (271656532831872917031210753194497738879749221529114016901458502214548685959837427201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_366eebe7cd514e3a
  have hBridge2 : q11EdgeS005G022082F00AtanP3 = N3.frac (376283448134720053846838651211259643622605000024172327398710401) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_abf14e9c42ec801c
  have hBridge3 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge10 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (376283448134720053846838651211259643622605000024172327398710401 : Int) * (721946538383511996801 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (271656532831872917031210753194497738879749221529114016901458502214548685959837427201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F00AtanP3 * (q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (271656532831872917031210753194497738879749221529114016901458502214548685959837427201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (271656532831872917031210753194497738879749221529114016901458502214548685959837427201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (271656532831872917031210753194497738879749221529114016901458502214548685959837427201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F00AtanP3 * (q11EdgeS005G022082F00AtanDown ^ 2)) = q11EdgeS005G022082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00AtanDown ^ 2) 3 q11EdgeS005G022082F00AtanP3 q11EdgeS005G022082F00AtanP4 q11EdgeS005G022082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a89074a2f17f6418 : q11EdgeS005G022082F00AtanP5 = N3.frac (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanP5_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP5 = N3.frac (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a89074a2f17f6418
  have hBridge2 : q11EdgeS005G022082F00AtanP4 = N3.frac (271656532831872917031210753194497738879749221529114016901458502214548685959837427201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_366eebe7cd514e3a
  have hBridge3 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge10 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (271656532831872917031210753194497738879749221529114016901458502214548685959837427201 : Int) * (721946538383511996801 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F00AtanP4 * (q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F00AtanP4 * (q11EdgeS005G022082F00AtanDown ^ 2)) = q11EdgeS005G022082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00AtanDown ^ 2) 4 q11EdgeS005G022082F00AtanP4 q11EdgeS005G022082F00AtanP5 q11EdgeS005G022082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4f89c34824d2b12 : q11EdgeS005G022082F00AtanP6 = N3.frac (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanP6_exact : (q11EdgeS005G022082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G022082F00AtanP6 = N3.frac (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b4f89c34824d2b12
  have hBridge2 : q11EdgeS005G022082F00AtanP5 = N3.frac (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a89074a2f17f6418
  have hBridge3 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26869062849 : Int) * (26869062849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (721946538383511996801 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F00AtanDown ^ 2) = (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanDown) := pow_two q11EdgeS005G022082F00AtanDown
  have hBridge10 : (q11EdgeS005G022082F00AtanDown ^ 2) = N3.frac (721946538383511996801) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196121493507237527857031838844452320029347966155191047480037268002735170094694084676076905133189982384001 : Int) * (721946538383511996801 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F00AtanP5 * (q11EdgeS005G022082F00AtanDown ^ 2)) = N3.frac (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F00AtanP5 * (q11EdgeS005G022082F00AtanDown ^ 2)) = q11EdgeS005G022082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F00AtanDown ^ 2) 5 q11EdgeS005G022082F00AtanP5 q11EdgeS005G022082F00AtanP6 q11EdgeS005G022082F00AtanP5_exact hBridge19
def q11EdgeS005G022082F00AtanSeries : QI := ⟨((24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599 : Rat) / (5005 * 2 ^ 494)), ((24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G022082F00AtanShifted : QI := ⟨((18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Rat) / (477313995361328125 * 2 ^ 494)), ((18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G022082F00AtanPositive : QI := ⟨((18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Rat) / (477313995361328125 * 2 ^ 494)), ((18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G022082F00AtanValue : QI := ⟨((814672844467 : Rat) / 1099511627776), ((814672844469 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5dea6a2fed20f1b5 : q11EdgeS005G022082F00AtanSeries.lo = N3.frac (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fec1019578d68a36 : q11EdgeS005G022082F00AtanSeries.hi = N3.frac (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanSeries_exact : atser q11EdgeS005G022082F00AtanRatio = q11EdgeS005G022082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082F00AtanRatio q11EdgeS005G022082F00AtanDown q11EdgeS005G022082F00AtanUp q11EdgeS005G022082F00AtanH0 q11EdgeS005G022082F00AtanP6 q11EdgeS005G022082F00AtanSeries
    q11EdgeS005G022082F00AtanDown_exact q11EdgeS005G022082F00AtanUp_exact q11EdgeS005G022082F00AtanH0_exact q11EdgeS005G022082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F00AtanDown = N3.frac (26869062849) (274877906944) := by simp only [q11EdgeS005G022082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F00AtanUp = N3.frac (107476251397) (1099511627776) := by simp only [q11EdgeS005G022082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F00AtanH0 = N3.frac (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5212f7d1daa9f04e
  have hBridge7 : q11EdgeS005G022082F00AtanP6 = N3.frac (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b4f89c34824d2b12
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (26869062849 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (26869062849 : Int) * (945108272724304266367094993039482834715462934239667239993893275316438749754424783280386528244611952097426793960522077 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (25394173578939163782816312273531081824426452612215573100242284790675853130010622817803910016417392186522337898101841311765017373 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanH0) = N3.frac (25394173578939163782816312273531081824426452612215573100242284790675853130010622817803910016417392186522337898101841311765017373) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26869062849 : Int) * (141589233340154556770617716063379415915524568258773672879032015016260722418331276813579081752026165841080445541516237865580801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) = N3.frac (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) / (13 : Rat)) = N3.frac (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((25394173578939163782816312273531081824426452612215573100242284790675853130010622817803910016417392186522337898101841311765017373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanH0) - ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) / (13 : Rat))) = N3.frac (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((25394173578939163782816312273531081824426452612215573100242284790675853130010622817803910016417392186522337898101841311765017373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3804370009358338981243465889459778393567140499348580312253277985755021107628286346406472804226900083076487437319921633964324155956762049 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24943483587227556294597751906609699034609144755821753930223056826200209466313061338955846310975607589321382570907959469315307886879799410682228761835329 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanH0) + ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) / (13 : Rat))) = N3.frac (24943483587227556294597751906609699034609144755821753930223056826200209466313061338955846310975607589321382570907959469315307886879799410682228761835329) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((107476251397 : Int) * 274877906944 - (26869062849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082F00AtanUp - q11EdgeS005G022082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((24943483587227556294597751906609699034609144755821753930223056826200209466313061338955846310975607589321382570907959469315307886879799410682228761835329 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanH0) + ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F00AtanUp - q11EdgeS005G022082F00AtanDown)) = N3.frac (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082F00AtanSeries.lo = N3.frac (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5dea6a2fed20f1b5
  have hBridge52 : q11EdgeS005G022082F00AtanSeries.hi = N3.frac (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fec1019578d68a36
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanH0) - ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) / (13 : Rat))) = q11EdgeS005G022082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanH0) + ((q11EdgeS005G022082F00AtanDown * q11EdgeS005G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F00AtanUp - q11EdgeS005G022082F00AtanDown)) = q11EdgeS005G022082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_93a1b681a2760c05 : q11EdgeS005G022082F00AtanShifted.lo = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c582d8dc8c6987c : q11EdgeS005G022082F00AtanShifted.hi = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanShifted_exact : atanS q11EdgeS005G022082F00AtanReduced = q11EdgeS005G022082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082F00AtanReduced q11EdgeS005G022082F00AtanRatio q11EdgeS005G022082F00AtanIndex q11EdgeS005G022082F00AtanSeries q11EdgeS005G022082F00AtanShifted
    q11EdgeS005G022082F00AtanIndex_exact q11EdgeS005G022082F00AtanRatio_exact q11EdgeS005G022082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F00AtanSeries.lo = N3.frac (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5dea6a2fed20f1b5
  have hBridge9 : q11EdgeS005G022082F00AtanSeries.hi = N3.frac (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fec1019578d68a36
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (24943483587224626929690545985594141565874260726458707232038558419359774442264029972702972530488874605262127857843990573988571547221646881082142055057599 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G022082F00AtanSeries.lo) = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (24943483587460377274764120705790458436751830368265912330878418547269576406914603715724329933775453106686015316228382920236227068995469214275906608445249 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G022082F00AtanSeries.hi) = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082F00AtanShifted.lo = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93a1b681a2760c05
  have hBridge21 : q11EdgeS005G022082F00AtanShifted.hi = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c582d8dc8c6987c
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G022082F00AtanSeries.lo) = q11EdgeS005G022082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G022082F00AtanSeries.hi) = q11EdgeS005G022082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_22efc2be20f3550b : q11EdgeS005G022082F00AtanPositive.lo = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c319ecf8f5f5b51c : q11EdgeS005G022082F00AtanPositive.hi = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F00AtanPositive_exact : atanP q11EdgeS005G022082F00AtanMagnitude = q11EdgeS005G022082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082F00AtanMagnitude q11EdgeS005G022082F00AtanReduced q11EdgeS005G022082F00AtanShifted q11EdgeS005G022082F00AtanPositive
    q11EdgeS005G022082F00AtanReduced_exact q11EdgeS005G022082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F00AtanMagnitude = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (476431570914277577327 : Int) * 1 ≤ (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F00AtanShifted.lo = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93a1b681a2760c05
  have hBridge10 : q11EdgeS005G022082F00AtanShifted.hi = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c582d8dc8c6987c
  have hBridge11 : q11EdgeS005G022082F00AtanPositive.lo = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22efc2be20f3550b
  have hBridge12 : q11EdgeS005G022082F00AtanPositive.hi = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c319ecf8f5f5b51c
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082F00AtanShifted.lo = q11EdgeS005G022082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082F00AtanShifted.hi = q11EdgeS005G022082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082F00AtanValue_exact : atanI q11EdgeS005G022082F00AtanArgument = q11EdgeS005G022082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082F00AtanArgument q11EdgeS005G022082F00AtanMagnitude q11EdgeS005G022082F00AtanPositive q11EdgeS005G022082F00AtanValue
    q11EdgeS005G022082F00AtanMagnitude_exact q11EdgeS005G022082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F00AtanArgument = N3.frac (476431570914277577327) (520795031762500000000) := by simp only [q11EdgeS005G022082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 520795031762500000000 ≤ (476431570914277577327 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F00AtanPositive.lo = N3.frac (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_22efc2be20f3550b
  have hBridge10 : q11EdgeS005G022082F00AtanPositive.hi = N3.frac (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c319ecf8f5f5b51c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (814672844467 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9076440968097184310203177719211045257146521340732260666005020932194046467663880164011807728913043763947518828005510504369652072804608171886364417409671898934210985984 rfl
  have hInt13 : (18088620201474878330755699070249033620165123673034077421020602290923742806079557065833615896580952077263336246864959446284189555223882466477178598390400515637711279759 : Int) * 1099511627776 < ((814672844467 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15336608241795848686773219366905825618278062571827396537198229978626243458575068162085273592700670791763315219279864726242405924499825996797982974590328101065789014015 rfl
  have hBridge14 : (rdn q11EdgeS005G022082F00AtanPositive.lo) = N3.frac (814672844467) 1099511627776 := root129_rdn_cert (814672844467 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((814672844469 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9383607168633451369429175946173218900893230747496811183942592052120327867992189476984701325762103109454084328853742693797691834407875309892382698442432064244391346175 rfl
  have hInt17 : (18088620201497361235698170011323352013925418097788880691245226182078677070812455230896711024314520060530523669600489972425103132970606159311260939265402894447508908401 : Int) * 1099511627776 ≤ (814672844469 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15029442041259581627547221139943651974531353165062846019260658858699962058246758849112379995851611446256749718431632536814366162896558858791964693557567935755608653824 rfl
  have hBridge18 : (rup q11EdgeS005G022082F00AtanPositive.hi) = N3.frac (814672844469) 1099511627776 := root129_rup_cert (814672844469 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082F00AtanValue.lo = N3.frac (814672844467) (1099511627776) := by simp only [q11EdgeS005G022082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082F00AtanValue.hi = N3.frac (814672844469) (1099511627776) := by simp only [q11EdgeS005G022082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (814672844467 : Int) * 1099511627776 = (814672844467 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082F00AtanPositive.lo) = q11EdgeS005G022082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (814672844469 : Int) * 1099511627776 = (814672844469 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082F00AtanPositive.hi) = q11EdgeS005G022082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082F00 : EV := ⟨⟨((-391629703 : Rat) / 17179869184), ((-25064300517 : Rat) / 1099511627776)⟩, ⟨((44344653309 : Rat) / 274877906944), ((354757227663 : Rat) / 2199023255552)⟩, ⟨((814672844467 : Rat) / 1099511627776), ((814672844469 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082F00AtU_exact : edge q11EdgeS005G022082F00U q11EdgeS005G022082Y = q11EdgeS005G022082F00 := by
  refine q11Edge082_exact q11EdgeS005G022082F00U q11EdgeS005G022082Y q11EdgeS005G022082F00LogArgument q11EdgeS005G022082F00AtanArgument q11EdgeS005G022082F00LogValue q11EdgeS005G022082F00AtanValue q11EdgeS005G022082F00
    q11EdgeS005G022082F00LogArgument_exact q11EdgeS005G022082F00AtanArgument_exact q11EdgeS005G022082F00LogValue_exact q11EdgeS005G022082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F00U = N3.frac (1429294712742832731981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (1802050350894318845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (1429294712742832731981 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082F00LogValue.lo = N3.frac (44344653309) (137438953472) := by simp only [q11EdgeS005G022082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082F00LogValue.hi = N3.frac (354757227663) (1099511627776) := by simp only [q11EdgeS005G022082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (44344653309 : Int) * (274877906944 : Int) = (44344653309 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) = N3.frac (44344653309) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (354757227663 : Int) * (2199023255552 : Int) = (354757227663 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) = N3.frac (354757227663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082F00AtanValue.lo = N3.frac (814672844467) (1099511627776) := by simp only [q11EdgeS005G022082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082F00AtanValue.hi = N3.frac (814672844469) (1099511627776) := by simp only [q11EdgeS005G022082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((44344653309 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-230533253635 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) - (1 : Rat)) = N3.frac (-230533253635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (99068765732306224530835111936000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1429294712742832731981 : Int) * (-230533253635 : Int) * (99068765732306224530835111936000 : Int) = (-65899992106381584946031169800187 : Int) * 1802050350894318845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) - (1 : Rat))) = N3.frac (-65899992106381584946031169800187) (99068765732306224530835111936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (814672844467 : Int) * (12383595716538278066354388992 : Int) = (7955204435816952888432890625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.lo) = N3.frac (7955204435816952888432890625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (99068765732306224530835111936000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (99068765732306224530835111936000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-65899992106381584946031169800187 : Int) * 12383595716538278066354388992 + (7955204435816952888432890625 : Int) * 99068765732306224530835111936000) * (99068765732306224530835111936000 : Int) = (-2258356619845961838568044800187 : Int) * 99068765732306224530835111936000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.lo)) = N3.frac (-2258356619845961838568044800187) (99068765732306224530835111936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((354757227663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1844266027889 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1844266027889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1429294712742832731981 : Int) * (-1844266027889 : Int) * (3962750629292248981233404477440000 : Int) = (-2635999682552973394964533008218109 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) - (1 : Rat))) = N3.frac (-2635999682552973394964533008218109) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (814672844469 : Int) * (12383595716538278066354388992 : Int) = (7955204435836482702123984375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.hi) = N3.frac (7955204435836482702123984375) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-2635999682552973394964533008218109 : Int) * 12383595716538278066354388992 + (7955204435836482702123984375 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (-90334263085298930284858008218109 : Int) * 3962750629292248981233404477440000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.hi)) = N3.frac (-90334263085298930284858008218109) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (99068765732306224530835111936000 : Nat) := by decide +kernel
  have hInt79 : (-25064300992 : Int) * 99068765732306224530835111936000 ≤ (-2258356619845961838568044800187 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2258356619845961838568044800187 : Int) * 1099511627776 < ((-25064300992 : Int)+1) * 99068765732306224530835111936000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.lo))) = N3.frac (-25064300992) 1099511627776 := root129_rdn_cert (-25064300992 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((-25064300517 : Int)-1) * 3962750629292248981233404477440000 < (-90334263085298930284858008218109 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-90334263085298930284858008218109 : Int) * 1099511627776 ≤ (-25064300517 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.hi))) = N3.frac (-25064300517) 1099511627776 := root129_rup_cert (-25064300517 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082F00.g.lo = N3.frac (-391629703) (17179869184) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-25064300992 : Int) * 17179869184 = (-391629703 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.lo))) = q11EdgeS005G022082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082F00.g.hi = N3.frac (-25064300517) (1099511627776) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-25064300517 : Int) * 1099511627776 = (-25064300517 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F00AtanValue.hi))) = q11EdgeS005G022082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082F00.l.lo = N3.frac (44344653309) (274877906944) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (44344653309 : Int) * 274877906944 = (44344653309 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.lo) = q11EdgeS005G022082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082F00.l.hi = N3.frac (354757227663) (2199023255552) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (354757227663 : Int) * 2199023255552 = (354757227663 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F00LogValue.hi) = q11EdgeS005G022082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082F00.a.lo = N3.frac (814672844467) (1099511627776) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (814672844467 : Int) * 1099511627776 = (814672844467 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082F00AtanValue.lo = q11EdgeS005G022082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082F00.a.hi = N3.frac (814672844469) (1099511627776) := by simp only [q11EdgeS005G022082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (814672844469 : Int) * 1099511627776 = (814672844469 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082F00AtanValue.hi = q11EdgeS005G022082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082F00_exact : edge (q11EdgeS005G022082X + frequencyEdge 0) q11EdgeS005G022082Y = q11EdgeS005G022082F00 := by
  rw [q11EdgeS005G022082F00U_exact]
  exact q11EdgeS005G022082F00AtU_exact

end Li2Lean.P0.Q11Data
end
