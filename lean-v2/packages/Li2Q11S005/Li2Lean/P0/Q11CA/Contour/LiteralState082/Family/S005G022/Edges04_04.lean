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

def q11EdgeS005G022082P04U : Rat := ((-823268225875065824269 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082P04LogArgument : Rat := ((3118817757712008856281599551853584389384361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082P04AtanArgument : Rat := ((-823268225875065824269 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082P04U_exact : q11EdgeS005G022082X - pinnedEdge 4 = q11EdgeS005G022082P04U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (24 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (-823268225875065824269 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 4) = N3.frac (-823268225875065824269) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P04U = N3.frac (-823268225875065824269) (1802050350894318845000) := by simp only [q11EdgeS005G022082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-823268225875065824269 : Int) * 1802050350894318845000 = (-823268225875065824269 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 4) = q11EdgeS005G022082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P04LogArgument_exact : q11EdgeS005G022082P04U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P04LogArgument := by
  have hBridge1 : q11EdgeS005G022082P04U = N3.frac (-823268225875065824269) (1802050350894318845000) := by simp only [q11EdgeS005G022082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-823268225875065824269 : Int) * (-823268225875065824269 : Int) * (3247385467158337676087497696522134025000000 : Int) = (677770571735478401573943301853584389384361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04U * q11EdgeS005G022082P04U) = N3.frac (677770571735478401573943301853584389384361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04U ^ 2) = (q11EdgeS005G022082P04U * q11EdgeS005G022082P04U) := pow_two q11EdgeS005G022082P04U
  have hBridge8 : (q11EdgeS005G022082P04U ^ 2) = N3.frac (677770571735478401573943301853584389384361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((677770571735478401573943301853584389384361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (3118817757712008856281599551853584389384361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P04U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P04LogArgument = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3118817757712008856281599551853584389384361 : Int) * 3247385467158337676087497696522134025000000 = (3118817757712008856281599551853584389384361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P04U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P04AtanArgument_exact : q11EdgeS005G022082P04U / q11EdgeS005G022082Y = q11EdgeS005G022082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P04U = N3.frac (-823268225875065824269) (1802050350894318845000) := by simp only [q11EdgeS005G022082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-823268225875065824269 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (-823268225875065824269 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04U / q11EdgeS005G022082Y) = N3.frac (-823268225875065824269) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P04AtanArgument = N3.frac (-823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-823268225875065824269 : Int) * 1562385095287500000000 = (-823268225875065824269 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P04U / q11EdgeS005G022082Y) = q11EdgeS005G022082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P04LogK : Int := 0
def q11EdgeS005G022082P04LogDown : Rat := ((527990351653 : Rat) / 549755813888)
def q11EdgeS005G022082P04LogUp : Rat := ((1055980703307 : Rat) / 1099511627776)
def q11EdgeS005G022082P04LogY : Rat := ((-21765462235 : Rat) / 1077746165541)
theorem q11EdgeS005G022082P04LogK_exact : logRed q11EdgeS005G022082P04LogArgument = q11EdgeS005G022082P04LogK := by
  have hBridge1 : q11EdgeS005G022082P04LogArgument = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1391421409400889499470626675906120957070759 : Int) * 3118817757712008856281599551853584389384361 + (1336333442391603009877853468717188587748957 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P04LogArgument.num = (3118817757712008856281599551853584389384361 : Int) ∧ q11EdgeS005G022082P04LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (-1391421409400889499470626675906120957070759) (1336333442391603009877853468717188587748957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3118817757712008856281599551853584389384361 := by decide +kernel
  have hInt6 : (3118817757712008856281599551853584389384361 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3118817757712008856281599551853584389384361 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3118817757712008856281599551853584389384361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (3118817757712008856281599551853584389384361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P04LogArgument / pow2z (0 : Int)) = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3118817757712008856281599551853584389384361 : Int) * 3 ≤ (4 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3247385467158337676087497696522134025000000 ≤ (3118817757712008856281599551853584389384361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 141 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3118817757712008856281599551853584389384361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G022082P04LogDown_exact : rdn (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK) = q11EdgeS005G022082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogArgument = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3118817757712008856281599551853584389384361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (3118817757712008856281599551853584389384361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK) = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : (1055980703306 : Int) * 3247385467158337676087497696522134025000000 ≤ (3118817757712008856281599551853584389384361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3118817757712008856281599551853584389384361 : Int) * 1099511627776 < ((1055980703306 : Int)+1) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK)) = N3.frac (1055980703306) 1099511627776 := root129_rdn_cert (1055980703306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P04LogDown = N3.frac (527990351653) (549755813888) := by simp only [q11EdgeS005G022082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1055980703306 : Int) * 549755813888 = (527990351653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK)) = q11EdgeS005G022082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P04LogUp_exact : rup (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK) = q11EdgeS005G022082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogArgument = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3118817757712008856281599551853584389384361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (3118817757712008856281599551853584389384361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK) = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : ((1055980703307 : Int)-1) * 3247385467158337676087497696522134025000000 < (3118817757712008856281599551853584389384361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3118817757712008856281599551853584389384361 : Int) * 1099511627776 ≤ (1055980703307 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK)) = N3.frac (1055980703307) 1099511627776 := root129_rup_cert (1055980703307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P04LogUp = N3.frac (1055980703307) (1099511627776) := by simp only [q11EdgeS005G022082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1055980703307 : Int) * 1099511627776 = (1055980703307 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P04LogArgument / pow2z q11EdgeS005G022082P04LogK)) = q11EdgeS005G022082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P04LogY_exact : logCoordinate q11EdgeS005G022082P04LogDown = q11EdgeS005G022082P04LogY := by
  have hBridge1 : q11EdgeS005G022082P04LogDown = N3.frac (527990351653) (549755813888) := by simp only [q11EdgeS005G022082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((527990351653 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-21765462235 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P04LogDown - (1 : Rat)) = N3.frac (-21765462235) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((527990351653 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1077746165541 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P04LogDown + (1 : Rat)) = N3.frac (1077746165541) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-21765462235 : Int) * 549755813888 * (1077746165541 : Int) = (-21765462235 : Int) * 549755813888 * (1077746165541 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P04LogDown - (1 : Rat)) / (q11EdgeS005G022082P04LogDown + (1 : Rat))) = N3.frac (-21765462235) (1077746165541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P04LogDown = ((q11EdgeS005G022082P04LogDown - (1 : Rat)) / (q11EdgeS005G022082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P04LogDown = N3.frac (-21765462235) (1077746165541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-21765462235 : Int) * 1077746165541 = (-21765462235 : Int) * 1077746165541 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P04LogDown = q11EdgeS005G022082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P04LogH0 : Rat := ((14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332 : Rat) / 14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807)
def q11EdgeS005G022082P04LogH1 : Rat := ((4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989 : Rat) / 12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847)
def q11EdgeS005G022082P04LogH2 : Rat := ((10972952518307375860804114342757322483357393603645043365894908398326049312 : Rat) / 54848778810041142454900584996989394460086780421402991332860563413060653435)
def q11EdgeS005G022082P04LogH3 : Rat := ((1349595855193505853531012943208898849806720155061 : Rat) / 9444174120996869727926342978226023245471678194327)
def q11EdgeS005G022082P04LogH4 : Rat := ((129102710998367103381884 : Rat) / 1161536797338328575822681)
def q11EdgeS005G022082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P04LogP1 : Rat := ((473735346303211195225 : Rat) / 1161536797338328575822681)
def q11EdgeS005G022082P04LogP2 : Rat := ((224425178337023437053914874609773062800625 : Rat) / 1349167731570981389703763282603717606495954027761)
def q11EdgeS005G022082P04LogP3 : Rat := ((106318139578649729124998237995762538783169109229036492127015625 : Rat) / 1567107966001175498711445285628268413145336583468656895224587526087447241)
def q11EdgeS005G022082P04LogP4 : Rat := ((50366660671604773815578079785926122012997204806854518567052756109754960168500390625 : Rat) / 1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121)
def q11EdgeS005G022082P04LogP5 : Rat := ((23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625 : Rat) / 2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401)
def q11EdgeS005G022082P04LogP6 : Rat := ((11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625 : Rat) / 2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081)
theorem q11EdgeS005G022082P04LogH6_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 6 0 = q11EdgeS005G022082P04LogH6 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P04LogH5_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 5 1 = q11EdgeS005G022082P04LogH5 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473735346303211195225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1161536797338328575822681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH6)) = q11EdgeS005G022082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 5 0 q11EdgeS005G022082P04LogH6 q11EdgeS005G022082P04LogH5 q11EdgeS005G022082P04LogH6_exact hBridge32
theorem q11EdgeS005G022082P04LogH4_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 4 2 = q11EdgeS005G022082P04LogH4 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH4 = N3.frac (129102710998367103381884) (1161536797338328575822681) := by simp only [q11EdgeS005G022082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473735346303211195225 : Int) * (1 : Int) * (1161536797338328575822681 : Int) = (43066849663928290475 : Int) * 1161536797338328575822681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH5) = N3.frac (43066849663928290475) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1161536797338328575822681 + (43066849663928290475 : Int) * 9) * (1161536797338328575822681 : Int) = (129102710998367103381884 : Int) * 9 * 1161536797338328575822681 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH5)) = N3.frac (129102710998367103381884) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129102710998367103381884 : Int) * 1161536797338328575822681 = (129102710998367103381884 : Int) * 1161536797338328575822681 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH5)) = q11EdgeS005G022082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 4 1 q11EdgeS005G022082P04LogH5 q11EdgeS005G022082P04LogH4 q11EdgeS005G022082P04LogH5_exact hBridge32
theorem q11EdgeS005G022082P04LogH3_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 3 3 = q11EdgeS005G022082P04LogH3 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH3 = N3.frac (1349595855193505853531012943208898849806720155061) (9444174120996869727926342978226023245471678194327) := by simp only [q11EdgeS005G022082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P04LogH4 = N3.frac (129102710998367103381884) (1161536797338328575822681) := by simp only [q11EdgeS005G022082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1349167731570981389703763282603717606495954027761 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473735346303211195225 : Int) * (129102710998367103381884 : Int) * (1349167731570981389703763282603717606495954027761 : Int) = (61160517503494832464237229311606187252303900 : Int) * 1161536797338328575822681 * 1161536797338328575822681 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH4) = N3.frac (61160517503494832464237229311606187252303900) (1349167731570981389703763282603717606495954027761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1349167731570981389703763282603717606495954027761 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9444174120996869727926342978226023245471678194327 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1349167731570981389703763282603717606495954027761 + (61160517503494832464237229311606187252303900 : Int) * 7) * (9444174120996869727926342978226023245471678194327 : Int) = (1349595855193505853531012943208898849806720155061 : Int) * 7 * 1349167731570981389703763282603717606495954027761 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH4)) = N3.frac (1349595855193505853531012943208898849806720155061) (9444174120996869727926342978226023245471678194327) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9444174120996869727926342978226023245471678194327 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9444174120996869727926342978226023245471678194327 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1349595855193505853531012943208898849806720155061 : Int) * 9444174120996869727926342978226023245471678194327 = (1349595855193505853531012943208898849806720155061 : Int) * 9444174120996869727926342978226023245471678194327 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH4)) = q11EdgeS005G022082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 3 2 q11EdgeS005G022082P04LogH4 q11EdgeS005G022082P04LogH3 q11EdgeS005G022082P04LogH4_exact hBridge32
theorem q11EdgeS005G022082P04LogH2_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 2 4 = q11EdgeS005G022082P04LogH2 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH2 = N3.frac (10972952518307375860804114342757322483357393603645043365894908398326049312) (54848778810041142454900584996989394460086780421402991332860563413060653435) := by simp only [q11EdgeS005G022082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P04LogH3 = N3.frac (1349595855193505853531012943208898849806720155061) (9444174120996869727926342978226023245471678194327) := by simp only [q11EdgeS005G022082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9444174120996869727926342978226023245471678194327 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10969755762008228490980116999397878892017356084280598266572112682612130687 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473735346303211195225 : Int) * (1349595855193505853531012943208898849806720155061 : Int) * (10969755762008228490980116999397878892017356084280598266572112682612130687 : Int) = (639351259829473964799468671888718268007503872889019864559143142783725 : Int) * 1161536797338328575822681 * 9444174120996869727926342978226023245471678194327 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH3) = N3.frac (639351259829473964799468671888718268007503872889019864559143142783725) (10969755762008228490980116999397878892017356084280598266572112682612130687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10969755762008228490980116999397878892017356084280598266572112682612130687 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54848778810041142454900584996989394460086780421402991332860563413060653435 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10969755762008228490980116999397878892017356084280598266572112682612130687 + (639351259829473964799468671888718268007503872889019864559143142783725 : Int) * 5) * (54848778810041142454900584996989394460086780421402991332860563413060653435 : Int) = (10972952518307375860804114342757322483357393603645043365894908398326049312 : Int) * 5 * 10969755762008228490980116999397878892017356084280598266572112682612130687 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH3)) = N3.frac (10972952518307375860804114342757322483357393603645043365894908398326049312) (54848778810041142454900584996989394460086780421402991332860563413060653435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54848778810041142454900584996989394460086780421402991332860563413060653435 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54848778810041142454900584996989394460086780421402991332860563413060653435 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10972952518307375860804114342757322483357393603645043365894908398326049312 : Int) * 54848778810041142454900584996989394460086780421402991332860563413060653435 = (10972952518307375860804114342757322483357393603645043365894908398326049312 : Int) * 54848778810041142454900584996989394460086780421402991332860563413060653435 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH3)) = q11EdgeS005G022082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 2 3 q11EdgeS005G022082P04LogH3 q11EdgeS005G022082P04LogH2 q11EdgeS005G022082P04LogH3_exact hBridge32
theorem q11EdgeS005G022082P04LogH1_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 1 5 = q11EdgeS005G022082P04LogH1 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH1 = N3.frac (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989) (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847) := by simp only [q11EdgeS005G022082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P04LogH2 = N3.frac (10972952518307375860804114342757322483357393603645043365894908398326049312) (54848778810041142454900584996989394460086780421402991332860563413060653435) := by simp only [q11EdgeS005G022082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54848778810041142454900584996989394460086780421402991332860563413060653435 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473735346303211195225 : Int) * (10972952518307375860804114342757322483357393603645043365894908398326049312 : Int) * (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) = (1039655092245807617198647615015486300030381434556106393105842509067849793766342750628761787040 : Int) * 1161536797338328575822681 * 54848778810041142454900584996989394460086780421402991332860563413060653435 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH2) = N3.frac (1039655092245807617198647615015486300030381434556106393105842509067849793766342750628761787040) (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 + (1039655092245807617198647615015486300030381434556106393105842509067849793766342750628761787040 : Int) * 3) * (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) = (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989 : Int) * 3 * 12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH2)) = N3.frac (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989) (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989 : Int) * 12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 = (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989 : Int) * 12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH2)) = q11EdgeS005G022082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 1 4 q11EdgeS005G022082P04LogH2 q11EdgeS005G022082P04LogH1 q11EdgeS005G022082P04LogH2_exact hBridge32
theorem q11EdgeS005G022082P04LogH0_exact : hsum (q11EdgeS005G022082P04LogY ^ 2) 0 6 = q11EdgeS005G022082P04LogH0 := by
  have hBridge1 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge8 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P04LogH0 = N3.frac (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332) (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807) := by simp only [q11EdgeS005G022082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P04LogH1 = N3.frac (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989) (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847) := by simp only [q11EdgeS005G022082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (473735346303211195225 : Int) * (4248297980221150425330559052227768132218471218529291281001068898286811767364696751380799198690989 : Int) * (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) = (2012568914859299361516827987269549732867715984605143905132353176884247015001504274537703236604245215148011030127327525 : Int) * 1161536797338328575822681 * 12741774975386713853140081213838257937755322511284205523823889167333231752712791225890511310711847 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH1) = N3.frac (2012568914859299361516827987269549732867715984605143905132353176884247015001504274537703236604245215148011030127327525) (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 + (2012568914859299361516827987269549732867715984605143905132353176884247015001504274537703236604245215148011030127327525 : Int) * 1) * (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) = (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332 : Int) * 1 * 14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH1)) = N3.frac (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332) (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332 : Int) * 14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 = (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332 : Int) * 14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P04LogY ^ 2) * q11EdgeS005G022082P04LogH1)) = q11EdgeS005G022082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 0 5 q11EdgeS005G022082P04LogH1 q11EdgeS005G022082P04LogH0 q11EdgeS005G022082P04LogH1_exact hBridge32
theorem q11EdgeS005G022082P04LogP0_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P04LogP0 := by
  have hBridge1 : q11EdgeS005G022082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P04LogP1_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P04LogP1 := by
  have hBridge1 : q11EdgeS005G022082P04LogP1 = N3.frac (473735346303211195225) (1161536797338328575822681) := by simp only [q11EdgeS005G022082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge10 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (473735346303211195225 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1 * 1161536797338328575822681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogP0 * (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (473735346303211195225 : Int) * 1161536797338328575822681 = (473735346303211195225 : Int) * 1161536797338328575822681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P04LogP0 * (q11EdgeS005G022082P04LogY ^ 2)) = q11EdgeS005G022082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 0 q11EdgeS005G022082P04LogP0 q11EdgeS005G022082P04LogP1 q11EdgeS005G022082P04LogP0_exact hBridge19
theorem q11EdgeS005G022082P04LogP2_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P04LogP2 := by
  have hBridge1 : q11EdgeS005G022082P04LogP2 = N3.frac (224425178337023437053914874609773062800625) (1349167731570981389703763282603717606495954027761) := by simp only [q11EdgeS005G022082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P04LogP1 = N3.frac (473735346303211195225) (1161536797338328575822681) := by simp only [q11EdgeS005G022082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge10 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge9.trans hBridge8
  have hInt11 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1349167731570981389703763282603717606495954027761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (473735346303211195225 : Int) * (473735346303211195225 : Int) * (1349167731570981389703763282603717606495954027761 : Int) = (224425178337023437053914874609773062800625 : Int) * 1161536797338328575822681 * 1161536797338328575822681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogP1 * (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (224425178337023437053914874609773062800625) (1349167731570981389703763282603717606495954027761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1349167731570981389703763282603717606495954027761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1349167731570981389703763282603717606495954027761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (224425178337023437053914874609773062800625 : Int) * 1349167731570981389703763282603717606495954027761 = (224425178337023437053914874609773062800625 : Int) * 1349167731570981389703763282603717606495954027761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P04LogP1 * (q11EdgeS005G022082P04LogY ^ 2)) = q11EdgeS005G022082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 1 q11EdgeS005G022082P04LogP1 q11EdgeS005G022082P04LogP2 q11EdgeS005G022082P04LogP1_exact hBridge19
theorem q11EdgeS005G022082P04LogP3_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P04LogP3 := by
  have hBridge1 : q11EdgeS005G022082P04LogP3 = N3.frac (106318139578649729124998237995762538783169109229036492127015625) (1567107966001175498711445285628268413145336583468656895224587526087447241) := by simp only [q11EdgeS005G022082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P04LogP2 = N3.frac (224425178337023437053914874609773062800625) (1349167731570981389703763282603717606495954027761) := by simp only [q11EdgeS005G022082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge10 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge9.trans hBridge8
  have hInt11 : (1349167731570981389703763282603717606495954027761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1567107966001175498711445285628268413145336583468656895224587526087447241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (224425178337023437053914874609773062800625 : Int) * (473735346303211195225 : Int) * (1567107966001175498711445285628268413145336583468656895224587526087447241 : Int) = (106318139578649729124998237995762538783169109229036492127015625 : Int) * 1349167731570981389703763282603717606495954027761 * 1161536797338328575822681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogP2 * (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (106318139578649729124998237995762538783169109229036492127015625) (1567107966001175498711445285628268413145336583468656895224587526087447241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1567107966001175498711445285628268413145336583468656895224587526087447241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1567107966001175498711445285628268413145336583468656895224587526087447241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106318139578649729124998237995762538783169109229036492127015625 : Int) * 1567107966001175498711445285628268413145336583468656895224587526087447241 = (106318139578649729124998237995762538783169109229036492127015625 : Int) * 1567107966001175498711445285628268413145336583468656895224587526087447241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P04LogP2 * (q11EdgeS005G022082P04LogY ^ 2)) = q11EdgeS005G022082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 2 q11EdgeS005G022082P04LogP2 q11EdgeS005G022082P04LogP3 q11EdgeS005G022082P04LogP2_exact hBridge19
theorem q11EdgeS005G022082P04LogP4_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P04LogP4 := by
  have hBridge1 : q11EdgeS005G022082P04LogP4 = N3.frac (50366660671604773815578079785926122012997204806854518567052756109754960168500390625) (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121) := by simp only [q11EdgeS005G022082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P04LogP3 = N3.frac (106318139578649729124998237995762538783169109229036492127015625) (1567107966001175498711445285628268413145336583468656895224587526087447241) := by simp only [q11EdgeS005G022082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge10 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge9.trans hBridge8
  have hInt11 : (1567107966001175498711445285628268413145336583468656895224587526087447241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106318139578649729124998237995762538783169109229036492127015625 : Int) * (473735346303211195225 : Int) * (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 : Int) = (50366660671604773815578079785926122012997204806854518567052756109754960168500390625 : Int) * 1567107966001175498711445285628268413145336583468656895224587526087447241 * 1161536797338328575822681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogP3 * (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (50366660671604773815578079785926122012997204806854518567052756109754960168500390625) (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50366660671604773815578079785926122012997204806854518567052756109754960168500390625 : Int) * 1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 = (50366660671604773815578079785926122012997204806854518567052756109754960168500390625 : Int) * 1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P04LogP3 * (q11EdgeS005G022082P04LogY ^ 2)) = q11EdgeS005G022082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 3 q11EdgeS005G022082P04LogP3 q11EdgeS005G022082P04LogP4 q11EdgeS005G022082P04LogP3_exact hBridge19
theorem q11EdgeS005G022082P04LogP5_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P04LogP5 := by
  have hBridge1 : q11EdgeS005G022082P04LogP5 = N3.frac (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625) (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401) := by simp only [q11EdgeS005G022082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P04LogP4 = N3.frac (50366660671604773815578079785926122012997204806854518567052756109754960168500390625) (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121) := by simp only [q11EdgeS005G022082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge10 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge9.trans hBridge8
  have hInt11 : (1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50366660671604773815578079785926122012997204806854518567052756109754960168500390625 : Int) * (473735346303211195225 : Int) * (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 : Int) = (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625 : Int) * 1820253567912387693305725887691179705393617501612029360546269881047604536101827317984358758673121 * 1161536797338328575822681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogP4 * (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625) (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625 : Int) * 2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 = (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625 : Int) * 2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P04LogP4 * (q11EdgeS005G022082P04LogY ^ 2)) = q11EdgeS005G022082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 4 q11EdgeS005G022082P04LogP4 q11EdgeS005G022082P04LogP5 q11EdgeS005G022082P04LogP4_exact hBridge19
theorem q11EdgeS005G022082P04LogP6_exact : (q11EdgeS005G022082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P04LogP6 := by
  have hBridge1 : q11EdgeS005G022082P04LogP6 = N3.frac (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625) (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081) := by simp only [q11EdgeS005G022082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P04LogP5 = N3.frac (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625) (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401) := by simp only [q11EdgeS005G022082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge10 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge9.trans hBridge8
  have hInt11 : (2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23860467435399015280503906504838530638466518905318153979096635463316400516309973608432802087285634765625 : Int) * (473735346303211195225 : Int) * (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 : Int) = (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625 : Int) * 2114291499616620575172503067976188898993920845871988754747257224185072214170208770651644207402580307230773166676536857401 * 1161536797338328575822681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P04LogP5 * (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625) (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625 : Int) * 2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 = (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625 : Int) * 2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P04LogP5 * (q11EdgeS005G022082P04LogY ^ 2)) = q11EdgeS005G022082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04LogY ^ 2) 5 q11EdgeS005G022082P04LogP5 q11EdgeS005G022082P04LogP6 q11EdgeS005G022082P04LogP5_exact hBridge19
def q11EdgeS005G022082P04LogPositive : QI := ⟨((-44416085831 : Rat) / 1099511627776), ((-44416085829 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P04LogPositive_exact : logPos q11EdgeS005G022082P04LogArgument q11EdgeS005G022082P04LogK = q11EdgeS005G022082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P04LogArgument q11EdgeS005G022082P04LogK q11EdgeS005G022082P04LogDown q11EdgeS005G022082P04LogUp q11EdgeS005G022082P04LogY q11EdgeS005G022082P04LogH0 q11EdgeS005G022082P04LogP6 q11EdgeS005G022082P04LogPositive
    q11EdgeS005G022082P04LogDown_exact q11EdgeS005G022082P04LogUp_exact q11EdgeS005G022082P04LogY_exact q11EdgeS005G022082P04LogH0_exact q11EdgeS005G022082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P04LogDown = N3.frac (527990351653) (549755813888) := by simp only [q11EdgeS005G022082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P04LogUp = N3.frac (1055980703307) (1099511627776) := by simp only [q11EdgeS005G022082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P04LogY = N3.frac (-21765462235) (1077746165541) := by simp only [q11EdgeS005G022082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P04LogH0 = N3.frac (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332) (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807) := by simp only [q11EdgeS005G022082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P04LogP6 = N3.frac (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625) (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081) := by simp only [q11EdgeS005G022082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (527990351653 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1077746165541 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-21765462235 : Int) * 1 < (0 : Int) * 1077746165541 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P04LogY) = N3.frac (21765462235) (1077746165541) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21765462235) (1077746165541))
  have hInt18 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-21765462235 : Int) * (14802053066231203325569038303820591842690313637088526427135932922472389746206462898836047155054666395830560177765885329332 : Int) * (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) = (-322173527013521209761279313087075547967425082268355817301626627235565981851258002737544609810021530798973619008058263806916183777020 : Int) * 1077746165541 * 14800040497316344026207521475833322292957445921103921283230800569295505499191461394561509451818062150615412166735758001807 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0) = N3.frac (-322173527013521209761279313087075547967425082268355817301626627235565981851258002737544609810021530798973619008058263806916183777020) (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-322173527013521209761279313087075547967425082268355817301626627235565981851258002737544609810021530798973619008058263806916183777020 : Int) * (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) = (-644347054027042419522558626174151095934850164536711634603253254471131963702516005475089219620043061597947238016116527613832367554040 : Int) * 1 * 15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) = N3.frac (-644347054027042419522558626174151095934850164536711634603253254471131963702516005475089219620043061597947238016116527613832367554040) (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2646758538904815384275431390255301455357180502115350054080486398511055202227630824956733288986047443763289171839183467181772574170591068288853131013474400821 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21765462235 : Int) * (11303546803465246001683331100410960117759280363548652473795197445542545810676971433536936218970898446504740374507968994140625 : Int) * (2646758538904815384275431390255301455357180502115350054080486398511055202227630824956733288986047443763289171839183467181772574170591068288853131013474400821 : Int) = (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * 1077746165541 * 2455827377104341422789458666759630099579357462378831723269030083927517317422181647226119350502830947342092958713623607760833185031078551958512081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) = N3.frac (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875) (2646758538904815384275431390255301455357180502115350054080486398511055202227630824956733288986047443763289171839183467181772574170591068288853131013474400821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1077746165541 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-21765462235 : Int) * (-21765462235 : Int) * (1161536797338328575822681 : Int) = (473735346303211195225 : Int) * 1077746165541 * 1077746165541 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) = N3.frac (473735346303211195225) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P04LogY ^ 2) = (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogY) := pow_two q11EdgeS005G022082P04LogY
  have hBridge39 : (q11EdgeS005G022082P04LogY ^ 2) = N3.frac (473735346303211195225) (1161536797338328575822681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1161536797338328575822681 - (473735346303211195225 : Int) * 1) * (1161536797338328575822681 : Int) = (1161063061992025364627456 : Int) * 1 * 1161536797338328575822681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2)) = N3.frac (1161063061992025364627456) (1161536797338328575822681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2646758538904815384275431390255301455357180502115350054080486398511055202227630824956733288986047443763289171839183467181772574170591068288853131013474400821 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1161536797338328575822681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2645679052593333654324860176906811818691758203585364937343205231195023742265728651266867359342296146434707514200264937181671821080270945078136649412400644096 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1161063061992025364627456 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * 1161536797338328575822681 * (2645679052593333654324860176906811818691758203585364937343205231195023742265728651266867359342296146434707514200264937181671821080270945078136649412400644096 : Int) = (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * 2646758538904815384275431390255301455357180502115350054080486398511055202227630824956733288986047443763289171839183467181772574170591068288853131013474400821 * (1161063061992025364627456 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))) = N3.frac (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875) (2645679052593333654324860176906811818691758203585364937343205231195023742265728651266867359342296146434707514200264937181671821080270945078136649412400644096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2645679052593333654324860176906811818691758203585364937343205231195023742265728651266867359342296146434707514200264937181671821080270945078136649412400644096 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * (1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 : Int) = (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * 1 * 2645679052593333654324860176906811818691758203585364937343205231195023742265728651266867359342296146434707514200264937181671821080270945078136649412400644096 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2)))) = N3.frac (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875) (1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G022082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G022082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1055980703307 : Int) * 549755813888 - (527990351653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P04LogUp - q11EdgeS005G022082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1055980703306 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (527990351653 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1055980703306 : Int) = (1 : Int) * 1099511627776 * (527990351653 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P04LogUp - q11EdgeS005G022082P04LogDown) / q11EdgeS005G022082P04LogDown) = N3.frac (1) (1055980703306) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-644347054027042419522558626174151095934850164536711634603253254471131963702516005475089219620043061597947238016116527613832367554040 : Int) * 1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 - (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * 15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587) * (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 : Int) = (-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245 : Int) * 15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 * 1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) = N3.frac (-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245) (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245 : Int) * 1 + (0 : Int) * 9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336) * (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 : Int) = (-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245 : Int) * 9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogK : Rat) * L2.lo)) = N3.frac (-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245) (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-644347054027042419522558626174151095934850164536711634603253254471131963702516005475089219620043061597947238016116527613832367554040 : Int) * 1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 + (246026921072377778984623289494995745423180769573595266003528697125324749928047081520821997751614780701419094369832955848518709716796875 : Int) * 15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587) * (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) = (-124687927255696478267011257894100026223755962706819153620288468156718053489977152130017851257555508944476567463709497609653597606860270290467310125085427665 : Int) * 15950686895834204475113957882912772398869721210154621972781095537665910911478876593796799282765945373990984476076741737019602399132587 * 1322839526296666827162430088453405909345879101792682468671602615597511871132864325633433679671148073217353757100132468590835910540135472539068324706200322048 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) = N3.frac (-124687927255696478267011257894100026223755962706819153620288468156718053489977152130017851257555508944476567463709497609653597606860270290467310125085427665) (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1055980703306 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-124687927255696478267011257894100026223755962706819153620288468156718053489977152130017851257555508944476567463709497609653597606860270290467310125085427665 : Int) * 1055980703306 + (1 : Int) * 3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112) * (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) = (-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913 : Int) * 3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 * 1055980703306 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogUp - q11EdgeS005G022082P04LogDown) / q11EdgeS005G022082P04LogDown)) = N3.frac (-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913) (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913 : Int) * 1 + (0 : Int) * 3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112) * (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Int) = (-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913 : Int) * 3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogUp - q11EdgeS005G022082P04LogDown) / q11EdgeS005G022082P04LogDown)) + ((q11EdgeS005G022082P04LogK : Rat) * L2.hi)) = N3.frac (-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913) (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 : Nat) := by decide +kernel
  have hInt114 : (-44416085831 : Int) * 9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 ≤ (-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-374063781767089434804478150577313367577052614173387401296789935244184494193980858149808100271659185974721210359651099758780660141758472253281192311291439245 : Int) * 1099511627776 < ((-44416085831 : Int)+1) * 9259876684076667790137010619173841365421153712548777280701218309182583097930050279434035757698036512521476299700927280135851373780948307773478272943402254336 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogK : Rat) * L2.lo))) = N3.frac (-44416085831) 1099511627776 := root129_rdn_cert (-44416085831 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 : Nat) := by decide +kernel
  have hInt118 : ((-44416085829 : Int)-1) * 3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 < (-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-124687927252773483981513928108124930971266074507402111701899064659060973703253882859026861349707951423881111813413443537180283467266140165018879194616104913 : Int) * 1099511627776 ≤ (-44416085829 : Int) * 3086625561358889263379003539724613788473717904182925760233739436394194365976683426478011919232678837507158766566975760045283791260316102591159424314467418112 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogUp - q11EdgeS005G022082P04LogDown) / q11EdgeS005G022082P04LogDown)) + ((q11EdgeS005G022082P04LogK : Rat) * L2.hi))) = N3.frac (-44416085829) 1099511627776 := root129_rup_cert (-44416085829 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P04LogPositive.lo = N3.frac (-44416085831) (1099511627776) := by simp only [q11EdgeS005G022082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P04LogPositive.hi = N3.frac (-44416085829) (1099511627776) := by simp only [q11EdgeS005G022082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-44416085831 : Int) * 1099511627776 = (-44416085831 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogK : Rat) * L2.lo))) = q11EdgeS005G022082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-44416085829 : Int) * 1099511627776 = (-44416085829 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P04LogY * q11EdgeS005G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P04LogY) * q11EdgeS005G022082P04LogP6) / ((1 : Rat) - (q11EdgeS005G022082P04LogY ^ 2))))) + ((q11EdgeS005G022082P04LogUp - q11EdgeS005G022082P04LogDown) / q11EdgeS005G022082P04LogDown)) + ((q11EdgeS005G022082P04LogK : Rat) * L2.hi))) = q11EdgeS005G022082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P04LogValue : QI := ⟨((-44416085831 : Rat) / 1099511627776), ((-44416085829 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P04LogValue_exact : logI q11EdgeS005G022082P04LogArgument = q11EdgeS005G022082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P04LogArgument q11EdgeS005G022082P04LogK q11EdgeS005G022082P04LogPositive q11EdgeS005G022082P04LogValue q11EdgeS005G022082P04LogK_exact q11EdgeS005G022082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P04LogArgument = N3.frac (3118817757712008856281599551853584389384361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (3118817757712008856281599551853584389384361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P04LogPositive.lo = N3.frac (-44416085831) (1099511627776) := by simp only [q11EdgeS005G022082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P04LogPositive.hi = N3.frac (-44416085829) (1099511627776) := by simp only [q11EdgeS005G022082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P04LogValue.lo = N3.frac (-44416085831) (1099511627776) := by simp only [q11EdgeS005G022082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P04LogValue.hi = N3.frac (-44416085829) (1099511627776) := by simp only [q11EdgeS005G022082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-44416085831 : Int) * 1099511627776 = (-44416085831 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P04LogPositive.lo = q11EdgeS005G022082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-44416085829 : Int) * 1099511627776 = (-44416085829 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P04LogPositive.hi = q11EdgeS005G022082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P04AtanMagnitude : Rat := ((823268225875065824269 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082P04AtanReduced : Rat := ((823268225875065824269 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082P04AtanRatio : Rat := ((84151356462631648538 : Rat) / 3948038416450065824269)
def q11EdgeS005G022082P04AtanDown : Rat := ((11717894453 : Rat) / 549755813888)
def q11EdgeS005G022082P04AtanUp : Rat := ((23435788907 : Rat) / 1099511627776)
def q11EdgeS005G022082P04AtanIndex : Nat := 2
theorem q11EdgeS005G022082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P04AtanArgument = q11EdgeS005G022082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P04AtanArgument = N3.frac (-823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-823268225875065824269 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P04AtanArgument) = N3.frac (823268225875065824269) (1562385095287500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-823268225875065824269) (1562385095287500000000))
  have hBridge8 : q11EdgeS005G022082P04AtanMagnitude = N3.frac (823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (823268225875065824269 : Int) * 1562385095287500000000 = (823268225875065824269 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P04AtanArgument) = q11EdgeS005G022082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P04AtanMagnitude = q11EdgeS005G022082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P04AtanMagnitude = N3.frac (823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (823268225875065824269 : Int) * 1 ≤ (1 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P04AtanReduced = N3.frac (823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (823268225875065824269 : Int) * 1562385095287500000000 = (823268225875065824269 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P04AtanMagnitude = q11EdgeS005G022082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P04AtanIndex_exact : atIdx q11EdgeS005G022082P04AtanReduced = q11EdgeS005G022082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P04AtanReduced = N3.frac (823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1562385095287500000000 ≤ (823268225875065824269 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1562385095287500000000 ≤ (823268225875065824269 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (823268225875065824269 : Int) * 8 < (5 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G022082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G022082P04AtanIndex]
theorem q11EdgeS005G022082P04AtanRatio_exact : (q11EdgeS005G022082P04AtanReduced - (q11EdgeS005G022082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P04AtanReduced * ((q11EdgeS005G022082P04AtanIndex : Rat) / 4)) = q11EdgeS005G022082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P04AtanReduced = N3.frac (823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G022082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G022082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((823268225875065824269 : Int) * 2 - (1 : Int) * 1562385095287500000000) * (1562385095287500000000 : Int) = (42075678231315824269 : Int) * 1562385095287500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P04AtanReduced - ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (42075678231315824269) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3124770190575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (823268225875065824269 : Int) * (1 : Int) * (3124770190575000000000 : Int) = (823268225875065824269 : Int) * 1562385095287500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P04AtanReduced * ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (823268225875065824269) (3124770190575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3124770190575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3124770190575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3124770190575000000000 + (823268225875065824269 : Int) * 1) * (3124770190575000000000 : Int) = (3948038416450065824269 : Int) * 1 * 3124770190575000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P04AtanReduced * ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3948038416450065824269) (3124770190575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3124770190575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3948038416450065824269 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3948038416450065824269 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (42075678231315824269 : Int) * 3124770190575000000000 * (3948038416450065824269 : Int) = (84151356462631648538 : Int) * 1562385095287500000000 * (3948038416450065824269 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P04AtanReduced - ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P04AtanReduced * ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (84151356462631648538) (3948038416450065824269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P04AtanRatio = N3.frac (84151356462631648538) (3948038416450065824269) := by simp only [q11EdgeS005G022082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3948038416450065824269 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3948038416450065824269 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (84151356462631648538 : Int) * 3948038416450065824269 = (84151356462631648538 : Int) * 3948038416450065824269 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P04AtanReduced - ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P04AtanReduced * ((q11EdgeS005G022082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P04AtanDown_exact : rdn q11EdgeS005G022082P04AtanRatio = q11EdgeS005G022082P04AtanDown := by
  have hBridge1 : q11EdgeS005G022082P04AtanRatio = N3.frac (84151356462631648538) (3948038416450065824269) := by simp only [q11EdgeS005G022082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3948038416450065824269 : Nat) := by decide +kernel
  have hInt3 : (23435788906 : Int) * 3948038416450065824269 ≤ (84151356462631648538 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (84151356462631648538 : Int) * 1099511627776 < ((23435788906 : Int)+1) * 3948038416450065824269 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P04AtanRatio) = N3.frac (23435788906) 1099511627776 := root129_rdn_cert (23435788906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23435788906 : Int) * 549755813888 = (11717894453 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P04AtanRatio) = q11EdgeS005G022082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P04AtanUp_exact : rup q11EdgeS005G022082P04AtanRatio = q11EdgeS005G022082P04AtanUp := by
  have hBridge1 : q11EdgeS005G022082P04AtanRatio = N3.frac (84151356462631648538) (3948038416450065824269) := by simp only [q11EdgeS005G022082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3948038416450065824269 : Nat) := by decide +kernel
  have hInt3 : ((23435788907 : Int)-1) * 3948038416450065824269 < (84151356462631648538 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (84151356462631648538 : Int) * 1099511627776 ≤ (23435788907 : Int) * 3948038416450065824269 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P04AtanRatio) = N3.frac (23435788907) 1099511627776 := root129_rup_cert (23435788907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P04AtanUp = N3.frac (23435788907) (1099511627776) := by simp only [q11EdgeS005G022082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23435788907 : Int) * 1099511627776 = (23435788907 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P04AtanRatio) = q11EdgeS005G022082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P04AtanH0 : Rat := ((8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G022082P04AtanH1 : Rat := ((9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G022082P04AtanH2 : Rat := ((19125434609172210841075847418801712922676783526295149063933394616054714637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G022082P04AtanH3 : Rat := ((9039847136988851170323336129210332118527883112975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G022082P04AtanH4 : Rat := ((3323310222486525396919103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G022082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P04AtanP1 : Rat := ((137309050411648169209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G022082P04AtanP2 : Rat := ((18853775324948538266108298113121495685681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G022082P04AtanP3 : Rat := ((2588793986543247183400862450413665278769209592244375766396329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G022082P04AtanP4 : Rat := ((355464844003638359687744477795883368510204195082638349814300548041545096348433761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G022082P04AtanP5 : Rat := ((48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G022082P04AtanP6 : Rat := ((6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G022082P04AtanH6_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 6 0 = q11EdgeS005G022082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P04AtanH5_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 5 1 = q11EdgeS005G022082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-137309050411648169209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH6)) = q11EdgeS005G022082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P04AtanDown ^ 2) 5 0 q11EdgeS005G022082P04AtanH6 q11EdgeS005G022082P04AtanH5 q11EdgeS005G022082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc4d7ebe2d2841a3 : q11EdgeS005G022082P04AtanH4 = N3.frac (3323310222486525396919103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanH4_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 4 2 = q11EdgeS005G022082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH4 = N3.frac (3323310222486525396919103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc4d7ebe2d2841a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-137309050411648169209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-137309050411648169209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH5) = N3.frac (-137309050411648169209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-137309050411648169209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323310222486525396919103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH5)) = N3.frac (3323310222486525396919103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323310222486525396919103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323310222486525396919103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH5)) = q11EdgeS005G022082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P04AtanDown ^ 2) 4 1 q11EdgeS005G022082P04AtanH5 q11EdgeS005G022082P04AtanH4 q11EdgeS005G022082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bda6403d764f57a4 : q11EdgeS005G022082P04AtanH3 = N3.frac (9039847136988851170323336129210332118527883112975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanH3_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 3 3 = q11EdgeS005G022082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH3 = N3.frac (9039847136988851170323336129210332118527883112975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bda6403d764f57a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P04AtanH4 = N3.frac (3323310222486525396919103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fc4d7ebe2d2841a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-137309050411648169209 : Int) * (3323310222486525396919103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-456320570872948008851967603095580799028499527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH4) = N3.frac (-456320570872948008851967603095580799028499527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-456320570872948008851967603095580799028499527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039847136988851170323336129210332118527883112975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH4)) = N3.frac (9039847136988851170323336129210332118527883112975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039847136988851170323336129210332118527883112975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039847136988851170323336129210332118527883112975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH4)) = q11EdgeS005G022082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P04AtanDown ^ 2) 3 2 q11EdgeS005G022082P04AtanH4 q11EdgeS005G022082P04AtanH3 q11EdgeS005G022082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05b7d985d41f357e : q11EdgeS005G022082P04AtanH2 = N3.frac (19125434609172210841075847418801712922676783526295149063933394616054714637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanH2_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 2 4 = q11EdgeS005G022082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH2 = N3.frac (19125434609172210841075847418801712922676783526295149063933394616054714637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05b7d985d41f357e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P04AtanH3 = N3.frac (9039847136988851170323336129210332118527883112975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bda6403d764f57a4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-137309050411648169209 : Int) * (9039847136988851170323336129210332118527883112975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1241252826246395538659166286040326303538108912232493395424506463386775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH3) = N3.frac (-1241252826246395538659166286040326303538108912232493395424506463386775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1241252826246395538659166286040326303538108912232493395424506463386775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125434609172210841075847418801712922676783526295149063933394616054714637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH3)) = N3.frac (19125434609172210841075847418801712922676783526295149063933394616054714637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125434609172210841075847418801712922676783526295149063933394616054714637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125434609172210841075847418801712922676783526295149063933394616054714637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH3)) = q11EdgeS005G022082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P04AtanDown ^ 2) 2 3 q11EdgeS005G022082P04AtanH3 q11EdgeS005G022082P04AtanH2 q11EdgeS005G022082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33903be61e90d63b : q11EdgeS005G022082P04AtanH1 = N3.frac (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanH1_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 1 5 = q11EdgeS005G022082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH1 = N3.frac (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33903be61e90d63b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P04AtanH2 = N3.frac (19125434609172210841075847418801712922676783526295149063933394616054714637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_05b7d985d41f357e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-137309050411648169209 : Int) * (19125434609172210841075847418801712922676783526295149063933394616054714637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2626095264895507699180012618748429985643426012264331455825292900751519600843025608893985012133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH2) = N3.frac (-2626095264895507699180012618748429985643426012264331455825292900751519600843025608893985012133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2626095264895507699180012618748429985643426012264331455825292900751519600843025608893985012133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH2)) = N3.frac (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH2)) = q11EdgeS005G022082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P04AtanDown ^ 2) 1 4 q11EdgeS005G022082P04AtanH2 q11EdgeS005G022082P04AtanH1 q11EdgeS005G022082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5401b844e093e64c : q11EdgeS005G022082P04AtanH0 = N3.frac (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanH0_exact : hsum (-q11EdgeS005G022082P04AtanDown ^ 2) 0 6 = q11EdgeS005G022082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge8 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (-137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P04AtanH0 = N3.frac (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5401b844e093e64c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P04AtanH1 = N3.frac (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33903be61e90d63b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-137309050411648169209 : Int) * (9634346664456398028106484325763410524569527368214040157953678836140903883823531330940016993158747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1322882991833137945609486743087096421490606155597398304706199236066450251152892441231003643529193141989497280454421123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH1) = N3.frac (-1322882991833137945609486743087096421490606155597398304706199236066450251152892441231003643529193141989497280454421123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1322882991833137945609486743087096421490606155597398304706199236066450251152892441231003643529193141989497280454421123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH1)) = N3.frac (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P04AtanDown ^ 2)) * q11EdgeS005G022082P04AtanH1)) = q11EdgeS005G022082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P04AtanDown ^ 2) 0 5 q11EdgeS005G022082P04AtanH1 q11EdgeS005G022082P04AtanH0 q11EdgeS005G022082P04AtanH1_exact hBridge33
theorem q11EdgeS005G022082P04AtanP0_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3664aba463f003a8 : q11EdgeS005G022082P04AtanP1 = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanP1_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP1 = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3664aba463f003a8
  have hBridge2 : q11EdgeS005G022082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge10 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (137309050411648169209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P04AtanP0 * (q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137309050411648169209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (137309050411648169209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P04AtanP0 * (q11EdgeS005G022082P04AtanDown ^ 2)) = q11EdgeS005G022082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04AtanDown ^ 2) 0 q11EdgeS005G022082P04AtanP0 q11EdgeS005G022082P04AtanP1 q11EdgeS005G022082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7823bf4e8127999c : q11EdgeS005G022082P04AtanP2 = N3.frac (18853775324948538266108298113121495685681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanP2_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP2 = N3.frac (18853775324948538266108298113121495685681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7823bf4e8127999c
  have hBridge2 : q11EdgeS005G022082P04AtanP1 = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3664aba463f003a8
  have hBridge3 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge10 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137309050411648169209 : Int) * (137309050411648169209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18853775324948538266108298113121495685681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P04AtanP1 * (q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (18853775324948538266108298113121495685681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18853775324948538266108298113121495685681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18853775324948538266108298113121495685681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P04AtanP1 * (q11EdgeS005G022082P04AtanDown ^ 2)) = q11EdgeS005G022082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04AtanDown ^ 2) 1 q11EdgeS005G022082P04AtanP1 q11EdgeS005G022082P04AtanP2 q11EdgeS005G022082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e331c1159aa5960 : q11EdgeS005G022082P04AtanP3 = N3.frac (2588793986543247183400862450413665278769209592244375766396329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanP3_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP3 = N3.frac (2588793986543247183400862450413665278769209592244375766396329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e331c1159aa5960
  have hBridge2 : q11EdgeS005G022082P04AtanP2 = N3.frac (18853775324948538266108298113121495685681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7823bf4e8127999c
  have hBridge3 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge10 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18853775324948538266108298113121495685681 : Int) * (137309050411648169209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2588793986543247183400862450413665278769209592244375766396329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P04AtanP2 * (q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (2588793986543247183400862450413665278769209592244375766396329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2588793986543247183400862450413665278769209592244375766396329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2588793986543247183400862450413665278769209592244375766396329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P04AtanP2 * (q11EdgeS005G022082P04AtanDown ^ 2)) = q11EdgeS005G022082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04AtanDown ^ 2) 2 q11EdgeS005G022082P04AtanP2 q11EdgeS005G022082P04AtanP3 q11EdgeS005G022082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9af768f3fe0034fb : q11EdgeS005G022082P04AtanP4 = N3.frac (355464844003638359687744477795883368510204195082638349814300548041545096348433761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanP4_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP4 = N3.frac (355464844003638359687744477795883368510204195082638349814300548041545096348433761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9af768f3fe0034fb
  have hBridge2 : q11EdgeS005G022082P04AtanP3 = N3.frac (2588793986543247183400862450413665278769209592244375766396329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e331c1159aa5960
  have hBridge3 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge10 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2588793986543247183400862450413665278769209592244375766396329 : Int) * (137309050411648169209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (355464844003638359687744477795883368510204195082638349814300548041545096348433761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P04AtanP3 * (q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (355464844003638359687744477795883368510204195082638349814300548041545096348433761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355464844003638359687744477795883368510204195082638349814300548041545096348433761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (355464844003638359687744477795883368510204195082638349814300548041545096348433761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P04AtanP3 * (q11EdgeS005G022082P04AtanDown ^ 2)) = q11EdgeS005G022082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04AtanDown ^ 2) 3 q11EdgeS005G022082P04AtanP3 q11EdgeS005G022082P04AtanP4 q11EdgeS005G022082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23236ac25a634ce2 : q11EdgeS005G022082P04AtanP5 = N3.frac (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanP5_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP5 = N3.frac (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_23236ac25a634ce2
  have hBridge2 : q11EdgeS005G022082P04AtanP4 = N3.frac (355464844003638359687744477795883368510204195082638349814300548041545096348433761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9af768f3fe0034fb
  have hBridge3 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge10 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355464844003638359687744477795883368510204195082638349814300548041545096348433761 : Int) * (137309050411648169209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P04AtanP4 * (q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P04AtanP4 * (q11EdgeS005G022082P04AtanDown ^ 2)) = q11EdgeS005G022082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04AtanDown ^ 2) 4 q11EdgeS005G022082P04AtanP4 q11EdgeS005G022082P04AtanP5 q11EdgeS005G022082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc93c32c0023eff2 : q11EdgeS005G022082P04AtanP6 = N3.frac (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanP6_exact : (q11EdgeS005G022082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P04AtanP6 = N3.frac (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bc93c32c0023eff2
  have hBridge2 : q11EdgeS005G022082P04AtanP5 = N3.frac (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_23236ac25a634ce2
  have hBridge3 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11717894453 : Int) * (11717894453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (137309050411648169209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P04AtanDown ^ 2) = (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanDown) := pow_two q11EdgeS005G022082P04AtanDown
  have hBridge10 : (q11EdgeS005G022082P04AtanDown ^ 2) = N3.frac (137309050411648169209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48808540184864231964543003389282682440211193576929182047088841828573643439949298094281318870256265049 : Int) * (137309050411648169209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P04AtanP5 * (q11EdgeS005G022082P04AtanDown ^ 2)) = N3.frac (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P04AtanP5 * (q11EdgeS005G022082P04AtanDown ^ 2)) = q11EdgeS005G022082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P04AtanDown ^ 2) 5 q11EdgeS005G022082P04AtanP5 q11EdgeS005G022082P04AtanP6 q11EdgeS005G022082P04AtanP5_exact hBridge19
def q11EdgeS005G022082P04AtanSeries : QI := ⟨((402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347 : Rat) / (45045 * 2 ^ 507)), ((402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G022082P04AtanShifted : QI := ⟨((872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G022082P04AtanPositive : QI := ⟨((872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G022082P04AtanValue : QI := ⟨((-533218178065 : Rat) / 1099511627776), ((-533218178063 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fe70f3319b6bb231 : q11EdgeS005G022082P04AtanSeries.lo = N3.frac (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30bbefcaa7cce576 : q11EdgeS005G022082P04AtanSeries.hi = N3.frac (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanSeries_exact : atser q11EdgeS005G022082P04AtanRatio = q11EdgeS005G022082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P04AtanRatio q11EdgeS005G022082P04AtanDown q11EdgeS005G022082P04AtanUp q11EdgeS005G022082P04AtanH0 q11EdgeS005G022082P04AtanP6 q11EdgeS005G022082P04AtanSeries
    q11EdgeS005G022082P04AtanDown_exact q11EdgeS005G022082P04AtanUp_exact q11EdgeS005G022082P04AtanH0_exact q11EdgeS005G022082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P04AtanDown = N3.frac (11717894453) (549755813888) := by simp only [q11EdgeS005G022082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P04AtanUp = N3.frac (23435788907) (1099511627776) := by simp only [q11EdgeS005G022082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P04AtanH0 = N3.frac (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5401b844e093e64c
  have hBridge7 : q11EdgeS005G022082P04AtanP6 = N3.frac (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bc93c32c0023eff2
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (11717894453 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11717894453 : Int) * (8736466011120606572169390445864760700992992374462820054779507346089464809796068532745996681039749699363288325849985095037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (102372986610533192066019044481989876206338176936589177974637945268814490936448051521072163366712093274677493905317196855266740129761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanH0) = N3.frac (102372986610533192066019044481989876206338176936589177974637945268814490936448051521072163366712093274677493905317196855266740129761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11717894453 : Int) * (6701854304762478278894300979961210054865578947695718343414422027011702402682690315378459819117458595977329162083104676241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) = N3.frac (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) / (13 : Rat)) = N3.frac (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((102372986610533192066019044481989876206338176936589177974637945268814490936448051521072163366712093274677493905317196855266740129761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanH0) - ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) / (13 : Rat))) = N3.frac (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((102372986610533192066019044481989876206338176936589177974637945268814490936448051521072163366712093274677493905317196855266740129761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (78531621382590415706788516426399927457077193211837235108146204950521443750482269165690074910119851437259913502128750210742774791173 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (402224376919742966932910202811400271989011222024351773403636432050216316200395122442731386228749410270479129595062245161302042246982326753872604321837752237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanH0) + ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) / (13 : Rat))) = N3.frac (402224376919742966932910202811400271989011222024351773403636432050216316200395122442731386228749410270479129595062245161302042246982326753872604321837752237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((23435788907 : Int) * 549755813888 - (11717894453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082P04AtanUp - q11EdgeS005G022082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((402224376919742966932910202811400271989011222024351773403636432050216316200395122442731386228749410270479129595062245161302042246982326753872604321837752237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanH0) + ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P04AtanUp - q11EdgeS005G022082P04AtanDown)) = N3.frac (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082P04AtanSeries.lo = N3.frac (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe70f3319b6bb231
  have hBridge52 : q11EdgeS005G022082P04AtanSeries.hi = N3.frac (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30bbefcaa7cce576
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanH0) - ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) / (13 : Rat))) = q11EdgeS005G022082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanH0) + ((q11EdgeS005G022082P04AtanDown * q11EdgeS005G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P04AtanUp - q11EdgeS005G022082P04AtanDown)) = q11EdgeS005G022082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a8af7f10774aed1d : q11EdgeS005G022082P04AtanShifted.lo = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34bcd7bd99bf4b62 : q11EdgeS005G022082P04AtanShifted.hi = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanShifted_exact : atanS q11EdgeS005G022082P04AtanReduced = q11EdgeS005G022082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P04AtanReduced q11EdgeS005G022082P04AtanRatio q11EdgeS005G022082P04AtanIndex q11EdgeS005G022082P04AtanSeries q11EdgeS005G022082P04AtanShifted
    q11EdgeS005G022082P04AtanIndex_exact q11EdgeS005G022082P04AtanRatio_exact q11EdgeS005G022082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P04AtanSeries.lo = N3.frac (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe70f3319b6bb231
  have hBridge9 : q11EdgeS005G022082P04AtanSeries.hi = N3.frac (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30bbefcaa7cce576
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (402224376919742966932365978675218920408163177605516821906358887101258284161095669242424272623558568145160897375935114590841831046412574514912156892534923347 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G022082P04AtanSeries.lo) = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (402224376936908392158616241637399301190187146858634683967154941021218601997065638797118146770536420574738772642046425350799571706006430033227284596693933997 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G022082P04AtanSeries.hi) = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P04AtanShifted.lo = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8af7f10774aed1d
  have hBridge21 : q11EdgeS005G022082P04AtanShifted.hi = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34bcd7bd99bf4b62
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G022082P04AtanSeries.lo) = q11EdgeS005G022082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G022082P04AtanSeries.hi) = q11EdgeS005G022082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9d42c86c244d2ceb : q11EdgeS005G022082P04AtanPositive.lo = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ade6e7576bd4ee99 : q11EdgeS005G022082P04AtanPositive.hi = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P04AtanPositive_exact : atanP q11EdgeS005G022082P04AtanMagnitude = q11EdgeS005G022082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P04AtanMagnitude q11EdgeS005G022082P04AtanReduced q11EdgeS005G022082P04AtanShifted q11EdgeS005G022082P04AtanPositive
    q11EdgeS005G022082P04AtanReduced_exact q11EdgeS005G022082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P04AtanMagnitude = N3.frac (823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (823268225875065824269 : Int) * 1 ≤ (1 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P04AtanShifted.lo = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8af7f10774aed1d
  have hBridge10 : q11EdgeS005G022082P04AtanShifted.hi = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34bcd7bd99bf4b62
  have hBridge11 : q11EdgeS005G022082P04AtanPositive.lo = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d42c86c244d2ceb
  have hBridge12 : q11EdgeS005G022082P04AtanPositive.hi = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ade6e7576bd4ee99
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P04AtanShifted.lo = q11EdgeS005G022082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P04AtanShifted.hi = q11EdgeS005G022082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P04AtanValue_exact : atanI q11EdgeS005G022082P04AtanArgument = q11EdgeS005G022082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P04AtanArgument q11EdgeS005G022082P04AtanMagnitude q11EdgeS005G022082P04AtanPositive q11EdgeS005G022082P04AtanValue
    q11EdgeS005G022082P04AtanMagnitude_exact q11EdgeS005G022082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P04AtanArgument = N3.frac (-823268225875065824269) (1562385095287500000000) := by simp only [q11EdgeS005G022082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-823268225875065824269 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P04AtanPositive.lo = N3.frac (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d42c86c244d2ceb
  have hBridge10 : q11EdgeS005G022082P04AtanPositive.hi = N3.frac (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ade6e7576bd4ee99
  have hBridge11 : (-q11EdgeS005G022082P04AtanPositive.hi) = N3.frac (-174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-533218178065 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (-174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206535020548639556727525104137646306040857492067512873938121654603650506490140572034540216548641156556156106757789472315204252812299721283306224915612007811763723600658432 rfl
  have hInt14 : (-174578032771150914551555064636330251113483959908079410495599628321642909976445770224494235310910849578497358199834590490949203681664783073863049143416268749202459723335993 : Int) * 1099511627776 < ((-533218178065 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153450037880759150632690056735398625139803252473526807317432202026941160646208464402756905787346032796533567769861756685308909592752543194445687987863192188236276399341567 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P04AtanPositive.hi)) = N3.frac (-533218178065) 1099511627776 := root129_rdn_cert (-533218178065 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P04AtanPositive.lo) = N3.frac (-872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-533218178063 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1032675104779302608263408425724865650222291958278665230738183243245809958068907928995703797937283323208134951039330802579311350035323442455857747005563380526807595599527935 rfl
  have hInt19 : (-872890163854117550239128716012160094246688520369454883274365722025527784299516567836070587704062145384786668296227213098410184184818020110093479036052880876954532704506339 : Int) * 1099511627776 ≤ (-533218178063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 767250187367690928537667378640359005681011764426533175539586039907148377612837253190781813742652623555313421598925342423254461989937879932901817511812619473192404400472064 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P04AtanPositive.lo)) = N3.frac (-533218178063) 1099511627776 := root129_rup_cert (-533218178063 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P04AtanValue.lo = N3.frac (-533218178065) (1099511627776) := by simp only [q11EdgeS005G022082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P04AtanValue.hi = N3.frac (-533218178063) (1099511627776) := by simp only [q11EdgeS005G022082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-533218178065 : Int) * 1099511627776 = (-533218178065 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P04AtanPositive.hi)) = q11EdgeS005G022082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-533218178063 : Int) * 1099511627776 = (-533218178063 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P04AtanPositive.lo)) = q11EdgeS005G022082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P04 : EV := ⟨⟨((12539054365 : Rat) / 274877906944), ((50156217463 : Rat) / 1099511627776)⟩, ⟨((-44416085831 : Rat) / 2199023255552), ((-44416085829 : Rat) / 2199023255552)⟩, ⟨((-533218178065 : Rat) / 1099511627776), ((-533218178063 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082P04AtU_exact : edge q11EdgeS005G022082P04U q11EdgeS005G022082Y = q11EdgeS005G022082P04 := by
  refine q11Edge082_exact q11EdgeS005G022082P04U q11EdgeS005G022082Y q11EdgeS005G022082P04LogArgument q11EdgeS005G022082P04AtanArgument q11EdgeS005G022082P04LogValue q11EdgeS005G022082P04AtanValue q11EdgeS005G022082P04
    q11EdgeS005G022082P04LogArgument_exact q11EdgeS005G022082P04AtanArgument_exact q11EdgeS005G022082P04LogValue_exact q11EdgeS005G022082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P04U = N3.frac (-823268225875065824269) (1802050350894318845000) := by simp only [q11EdgeS005G022082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1802050350894318845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-823268225875065824269 : Int) * 1 < (0 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P04LogValue.lo = N3.frac (-44416085831) (1099511627776) := by simp only [q11EdgeS005G022082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P04LogValue.hi = N3.frac (-44416085829) (1099511627776) := by simp only [q11EdgeS005G022082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-44416085831 : Int) * (2199023255552 : Int) = (-44416085831 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) = N3.frac (-44416085831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-44416085829 : Int) * (2199023255552 : Int) = (-44416085829 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) = N3.frac (-44416085829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P04AtanValue.lo = N3.frac (-533218178065) (1099511627776) := by simp only [q11EdgeS005G022082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P04AtanValue.hi = N3.frac (-533218178063) (1099511627776) := by simp only [q11EdgeS005G022082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-44416085829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2243439341381 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) - (1 : Rat)) = N3.frac (-2243439341381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-823268225875065824269 : Int) * (-2243439341381 : Int) * (3962750629292248981233404477440000 : Int) = (1846952326437062015188067245775489 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) - (1 : Rat))) = N3.frac (1846952326437062015188067245775489) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-533218178065 : Int) * (12383595716538278066354388992 : Int) = (-5206825837156951046054296875 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.lo) = N3.frac (-5206825837156951046054296875) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1846952326437062015188067245775489 : Int) * 12383595716538278066354388992 + (-5206825837156951046054296875 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (180768058546837680450692245775489 : Int) * 3962750629292248981233404477440000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.lo)) = N3.frac (180768058546837680450692245775489) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-44416085831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2243439341383 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) - (1 : Rat)) = N3.frac (-2243439341383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-823268225875065824269 : Int) * (-2243439341383 : Int) * (3962750629292248981233404477440000 : Int) = (1846952326438708551639817377424027 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) - (1 : Rat))) = N3.frac (1846952326438708551639817377424027) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-533218178063 : Int) * (12383595716538278066354388992 : Int) = (-5206825837137421232363203125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.hi) = N3.frac (-5206825837137421232363203125) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1846952326438708551639817377424027 : Int) * 12383595716538278066354388992 + (-5206825837137421232363203125 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (180768058554733757283592377424027 : Int) * 3962750629292248981233404477440000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.hi)) = N3.frac (180768058554733757283592377424027) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt79 : (50156217460 : Int) * 3962750629292248981233404477440000 ≤ (180768058546837680450692245775489 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (180768058546837680450692245775489 : Int) * 1099511627776 < ((50156217460 : Int)+1) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.lo))) = N3.frac (50156217460) 1099511627776 := root129_rdn_cert (50156217460 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((50156217463 : Int)-1) * 3962750629292248981233404477440000 < (180768058554733757283592377424027 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (180768058554733757283592377424027 : Int) * 1099511627776 ≤ (50156217463 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.hi))) = N3.frac (50156217463) 1099511627776 := root129_rup_cert (50156217463 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P04.g.lo = N3.frac (12539054365) (274877906944) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (50156217460 : Int) * 274877906944 = (12539054365 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.lo))) = q11EdgeS005G022082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P04.g.hi = N3.frac (50156217463) (1099511627776) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (50156217463 : Int) * 1099511627776 = (50156217463 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P04AtanValue.hi))) = q11EdgeS005G022082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P04.l.lo = N3.frac (-44416085831) (2199023255552) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-44416085831 : Int) * 2199023255552 = (-44416085831 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.lo) = q11EdgeS005G022082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P04.l.hi = N3.frac (-44416085829) (2199023255552) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-44416085829 : Int) * 2199023255552 = (-44416085829 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P04LogValue.hi) = q11EdgeS005G022082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P04.a.lo = N3.frac (-533218178065) (1099511627776) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-533218178065 : Int) * 1099511627776 = (-533218178065 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P04AtanValue.lo = q11EdgeS005G022082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P04.a.hi = N3.frac (-533218178063) (1099511627776) := by simp only [q11EdgeS005G022082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-533218178063 : Int) * 1099511627776 = (-533218178063 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P04AtanValue.hi = q11EdgeS005G022082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P04_exact : edge (q11EdgeS005G022082X - pinnedEdge 4) q11EdgeS005G022082Y = q11EdgeS005G022082P04 := by
  rw [q11EdgeS005G022082P04U_exact]
  exact q11EdgeS005G022082P04AtU_exact

end Li2Lean.P0.Q11Data
end
