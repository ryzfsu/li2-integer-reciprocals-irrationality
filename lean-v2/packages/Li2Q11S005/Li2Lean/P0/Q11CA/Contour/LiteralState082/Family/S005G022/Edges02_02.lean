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

def q11EdgeS005G022082P02U : Rat := ((-372755638151486113019 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082P02LogArgument : Rat := ((2579993951750252104143679194681605241294361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082P02AtanArgument : Rat := ((-372755638151486113019 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082P02U_exact : q11EdgeS005G022082X - pinnedEdge 2 = q11EdgeS005G022082P02U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (16 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (-372755638151486113019 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 2) = N3.frac (-372755638151486113019) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P02U = N3.frac (-372755638151486113019) (1802050350894318845000) := by simp only [q11EdgeS005G022082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-372755638151486113019 : Int) * 1802050350894318845000 = (-372755638151486113019 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 2) = q11EdgeS005G022082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P02LogArgument_exact : q11EdgeS005G022082P02U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P02LogArgument := by
  have hBridge1 : q11EdgeS005G022082P02U = N3.frac (-372755638151486113019) (1802050350894318845000) := by simp only [q11EdgeS005G022082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-372755638151486113019 : Int) * (-372755638151486113019 : Int) * (3247385467158337676087497696522134025000000 : Int) = (138946765773721649436022944681605241294361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02U * q11EdgeS005G022082P02U) = N3.frac (138946765773721649436022944681605241294361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02U ^ 2) = (q11EdgeS005G022082P02U * q11EdgeS005G022082P02U) := pow_two q11EdgeS005G022082P02U
  have hBridge8 : (q11EdgeS005G022082P02U ^ 2) = N3.frac (138946765773721649436022944681605241294361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((138946765773721649436022944681605241294361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (2579993951750252104143679194681605241294361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P02U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P02LogArgument = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2579993951750252104143679194681605241294361 : Int) * 3247385467158337676087497696522134025000000 = (2579993951750252104143679194681605241294361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P02U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P02AtanArgument_exact : q11EdgeS005G022082P02U / q11EdgeS005G022082Y = q11EdgeS005G022082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P02U = N3.frac (-372755638151486113019) (1802050350894318845000) := by simp only [q11EdgeS005G022082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-372755638151486113019 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (-372755638151486113019 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02U / q11EdgeS005G022082Y) = N3.frac (-372755638151486113019) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P02AtanArgument = N3.frac (-372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-372755638151486113019 : Int) * 1562385095287500000000 = (-372755638151486113019 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P02U / q11EdgeS005G022082Y) = q11EdgeS005G022082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P02LogK : Int := 0
def q11EdgeS005G022082P02LogDown : Rat := ((873543771821 : Rat) / 1099511627776)
def q11EdgeS005G022082P02LogUp : Rat := ((436771885911 : Rat) / 549755813888)
def q11EdgeS005G022082P02LogY : Rat := ((-225967855955 : Rat) / 1973055399597)
theorem q11EdgeS005G022082P02LogK_exact : logRed q11EdgeS005G022082P02LogArgument = q11EdgeS005G022082P02LogK := by
  have hBridge1 : q11EdgeS005G022082P02LogArgument = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-345296545863788189213393796748387996780759 : Int) * 2579993951750252104143679194681605241294361 + (274332384898053713530199827710187752186812 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P02LogArgument.num = (2579993951750252104143679194681605241294361 : Int) ∧ q11EdgeS005G022082P02LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (-345296545863788189213393796748387996780759) (274332384898053713530199827710187752186812) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2579993951750252104143679194681605241294361 := by decide +kernel
  have hInt6 : (2579993951750252104143679194681605241294361 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2579993951750252104143679194681605241294361 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1623692733579168838043748848261067012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2579993951750252104143679194681605241294361 : Int) * 2 * (1623692733579168838043748848261067012500000 : Int) = (2579993951750252104143679194681605241294361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G022082P02LogArgument / pow2z (-1 : Int)) = N3.frac (2579993951750252104143679194681605241294361) (1623692733579168838043748848261067012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (1623692733579168838043748848261067012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 1623692733579168838043748848261067012500000 < (2579993951750252104143679194681605241294361 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (140 : Int) - 141 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2579993951750252104143679194681605241294361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G022082P02LogArgument (-1) he hBridge43
theorem q11EdgeS005G022082P02LogDown_exact : rdn (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK) = q11EdgeS005G022082P02LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogArgument = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2579993951750252104143679194681605241294361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (2579993951750252104143679194681605241294361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK) = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : (873543771821 : Int) * 3247385467158337676087497696522134025000000 ≤ (2579993951750252104143679194681605241294361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2579993951750252104143679194681605241294361 : Int) * 1099511627776 < ((873543771821 : Int)+1) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK)) = N3.frac (873543771821) 1099511627776 := root129_rdn_cert (873543771821 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P02LogDown = N3.frac (873543771821) (1099511627776) := by simp only [q11EdgeS005G022082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (873543771821 : Int) * 1099511627776 = (873543771821 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK)) = q11EdgeS005G022082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P02LogUp_exact : rup (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK) = q11EdgeS005G022082P02LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P02LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P02LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogArgument = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2579993951750252104143679194681605241294361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (2579993951750252104143679194681605241294361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK) = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : ((873543771822 : Int)-1) * 3247385467158337676087497696522134025000000 < (2579993951750252104143679194681605241294361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2579993951750252104143679194681605241294361 : Int) * 1099511627776 ≤ (873543771822 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK)) = N3.frac (873543771822) 1099511627776 := root129_rup_cert (873543771822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P02LogUp = N3.frac (436771885911) (549755813888) := by simp only [q11EdgeS005G022082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (873543771822 : Int) * 549755813888 = (436771885911 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P02LogArgument / pow2z q11EdgeS005G022082P02LogK)) = q11EdgeS005G022082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P02LogY_exact : logCoordinate q11EdgeS005G022082P02LogDown = q11EdgeS005G022082P02LogY := by
  have hBridge1 : q11EdgeS005G022082P02LogDown = N3.frac (873543771821) (1099511627776) := by simp only [q11EdgeS005G022082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((873543771821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-225967855955 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P02LogDown - (1 : Rat)) = N3.frac (-225967855955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((873543771821 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1973055399597 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P02LogDown + (1 : Rat)) = N3.frac (1973055399597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-225967855955 : Int) * 1099511627776 * (1973055399597 : Int) = (-225967855955 : Int) * 1099511627776 * (1973055399597 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P02LogDown - (1 : Rat)) / (q11EdgeS005G022082P02LogDown + (1 : Rat))) = N3.frac (-225967855955) (1973055399597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P02LogDown = ((q11EdgeS005G022082P02LogDown - (1 : Rat)) / (q11EdgeS005G022082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P02LogDown = N3.frac (-225967855955) (1973055399597) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-225967855955 : Int) * 1973055399597 = (-225967855955 : Int) * 1973055399597 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P02LogDown = q11EdgeS005G022082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P02LogH0 : Rat := ((69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748 : Rat) / 68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773)
def q11EdgeS005G022082P02LogH1 : Rat := ((5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239 : Rat) / 17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997)
def q11EdgeS005G022082P02LogH2 : Rat := ((4585829119131953458940297463517144646283497195600354219150849031471512621408 : Rat) / 22714145685627227564157480430737078909647869000756804629680117342364986812665)
def q11EdgeS005G022082P02LogH3 : Rat := ((168424373154583599499596480834438049939934018676391 : Rat) / 1166938164181148114211170224176593727422091738212637)
def q11EdgeS005G022082P02LogH4 : Rat := ((4809108550665749720671636 : Rat) / 42822423708667650825386499)
def q11EdgeS005G022082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P02LogP1 : Rat := ((51061471924899628962025 : Rat) / 3892947609878877347762409)
def q11EdgeS005G022082P02LogP2 : Rat := ((2607273915137313019749722931641514178892100625 : Rat) / 15155041093261663820924288625670048408079113483281)
def q11EdgeS005G022082P02LogP3 : Rat := ((133131243818307046488739973828097109044620904918976373149740603765625 : Rat) / 58997781001629162504305143975940464700384075326641050986182122967181783929)
def q11EdgeS005G022082P02LogP4 : Rat := ((6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625 : Rat) / 229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961)
def q11EdgeS005G022082P02LogP5 : Rat := ((347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625 : Rat) / 894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049)
def q11EdgeS005G022082P02LogP6 : Rat := ((17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625 : Rat) / 3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041)
theorem q11EdgeS005G022082P02LogH6_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 6 0 = q11EdgeS005G022082P02LogH6 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P02LogH5_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 5 1 = q11EdgeS005G022082P02LogH5 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51061471924899628962025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3892947609878877347762409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH6)) = q11EdgeS005G022082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 5 0 q11EdgeS005G022082P02LogH6 q11EdgeS005G022082P02LogH5 q11EdgeS005G022082P02LogH6_exact hBridge32
theorem q11EdgeS005G022082P02LogH4_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 4 2 = q11EdgeS005G022082P02LogH4 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH4 = N3.frac (4809108550665749720671636) (42822423708667650825386499) := by simp only [q11EdgeS005G022082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42822423708667650825386499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51061471924899628962025 : Int) * (1 : Int) * (42822423708667650825386499 : Int) = (51061471924899628962025 : Int) * 3892947609878877347762409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH5) = N3.frac (51061471924899628962025) (42822423708667650825386499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42822423708667650825386499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42822423708667650825386499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42822423708667650825386499 + (51061471924899628962025 : Int) * 9) * (42822423708667650825386499 : Int) = (4809108550665749720671636 : Int) * 9 * 42822423708667650825386499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH5)) = N3.frac (4809108550665749720671636) (42822423708667650825386499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42822423708667650825386499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42822423708667650825386499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4809108550665749720671636 : Int) * 42822423708667650825386499 = (4809108550665749720671636 : Int) * 42822423708667650825386499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH5)) = q11EdgeS005G022082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 4 1 q11EdgeS005G022082P02LogH5 q11EdgeS005G022082P02LogH4 q11EdgeS005G022082P02LogH5_exact hBridge32
theorem q11EdgeS005G022082P02LogH3_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 3 3 = q11EdgeS005G022082P02LogH3 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH3 = N3.frac (168424373154583599499596480834438049939934018676391) (1166938164181148114211170224176593727422091738212637) := by simp only [q11EdgeS005G022082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P02LogH4 = N3.frac (4809108550665749720671636) (42822423708667650825386499) := by simp only [q11EdgeS005G022082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42822423708667650825386499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (166705452025878302030167174882370532488870248316091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51061471924899628962025 : Int) * (4809108550665749720671636 : Int) * (166705452025878302030167174882370532488870248316091 : Int) = (245560161243613924204186564581073921580538622900 : Int) * 3892947609878877347762409 * 42822423708667650825386499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH4) = N3.frac (245560161243613924204186564581073921580538622900) (166705452025878302030167174882370532488870248316091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (166705452025878302030167174882370532488870248316091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1166938164181148114211170224176593727422091738212637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 166705452025878302030167174882370532488870248316091 + (245560161243613924204186564581073921580538622900 : Int) * 7) * (1166938164181148114211170224176593727422091738212637 : Int) = (168424373154583599499596480834438049939934018676391 : Int) * 7 * 166705452025878302030167174882370532488870248316091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH4)) = N3.frac (168424373154583599499596480834438049939934018676391) (1166938164181148114211170224176593727422091738212637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1166938164181148114211170224176593727422091738212637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1166938164181148114211170224176593727422091738212637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168424373154583599499596480834438049939934018676391 : Int) * 1166938164181148114211170224176593727422091738212637 = (168424373154583599499596480834438049939934018676391 : Int) * 1166938164181148114211170224176593727422091738212637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH4)) = q11EdgeS005G022082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 3 2 q11EdgeS005G022082P02LogH4 q11EdgeS005G022082P02LogH3 q11EdgeS005G022082P02LogH4_exact hBridge32
theorem q11EdgeS005G022082P02LogH2_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 2 4 = q11EdgeS005G022082P02LogH2 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH2 = N3.frac (4585829119131953458940297463517144646283497195600354219150849031471512621408) (22714145685627227564157480430737078909647869000756804629680117342364986812665) := by simp only [q11EdgeS005G022082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P02LogH3 = N3.frac (168424373154583599499596480834438049939934018676391) (1166938164181148114211170224176593727422091738212637) := by simp only [q11EdgeS005G022082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1166938164181148114211170224176593727422091738212637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4542829137125445512831496086147415781929573800151360925936023468472997362533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51061471924899628962025 : Int) * (168424373154583599499596480834438049939934018676391 : Int) * (4542829137125445512831496086147415781929573800151360925936023468472997362533 : Int) = (8599996401301589221760275473945772870784679089798658642965112599703051775 : Int) * 3892947609878877347762409 * 1166938164181148114211170224176593727422091738212637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH3) = N3.frac (8599996401301589221760275473945772870784679089798658642965112599703051775) (4542829137125445512831496086147415781929573800151360925936023468472997362533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4542829137125445512831496086147415781929573800151360925936023468472997362533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22714145685627227564157480430737078909647869000756804629680117342364986812665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4542829137125445512831496086147415781929573800151360925936023468472997362533 + (8599996401301589221760275473945772870784679089798658642965112599703051775 : Int) * 5) * (22714145685627227564157480430737078909647869000756804629680117342364986812665 : Int) = (4585829119131953458940297463517144646283497195600354219150849031471512621408 : Int) * 5 * 4542829137125445512831496086147415781929573800151360925936023468472997362533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH3)) = N3.frac (4585829119131953458940297463517144646283497195600354219150849031471512621408) (22714145685627227564157480430737078909647869000756804629680117342364986812665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22714145685627227564157480430737078909647869000756804629680117342364986812665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22714145685627227564157480430737078909647869000756804629680117342364986812665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4585829119131953458940297463517144646283497195600354219150849031471512621408 : Int) * 22714145685627227564157480430737078909647869000756804629680117342364986812665 = (4585829119131953458940297463517144646283497195600354219150849031471512621408 : Int) * 22714145685627227564157480430737078909647869000756804629680117342364986812665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH3)) = q11EdgeS005G022082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 2 3 q11EdgeS005G022082P02LogH3 q11EdgeS005G022082P02LogH2 q11EdgeS005G022082P02LogH3_exact hBridge32
theorem q11EdgeS005G022082P02LogH1_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 1 5 = q11EdgeS005G022082P02LogH1 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH1 = N3.frac (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239) (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997) := by simp only [q11EdgeS005G022082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P02LogH2 = N3.frac (4585829119131953458940297463517144646283497195600354219150849031471512621408) (22714145685627227564157480430737078909647869000756804629680117342364986812665) := by simp only [q11EdgeS005G022082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22714145685627227564157480430737078909647869000756804629680117342364986812665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51061471924899628962025 : Int) * (4585829119131953458940297463517144646283497195600354219150849031471512621408 : Int) * (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) = (46831836963788687497084677016973232782480074428321606328318193200828448362983285361389193166806240 : Int) * 3892947609878877347762409 * 22714145685627227564157480430737078909647869000756804629680117342364986812665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH2) = N3.frac (46831836963788687497084677016973232782480074428321606328318193200828448362983285361389193166806240) (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 + (46831836963788687497084677016973232782480074428321606328318193200828448362983285361389193166806240 : Int) * 3) * (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) = (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239 : Int) * 3 * 17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH2)) = N3.frac (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239) (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239 : Int) * 17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 = (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239 : Int) * 17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH2)) = q11EdgeS005G022082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 1 4 q11EdgeS005G022082P02LogH2 q11EdgeS005G022082P02LogH1 q11EdgeS005G022082P02LogH2_exact hBridge32
theorem q11EdgeS005G022082P02LogH0_exact : hsum (q11EdgeS005G022082P02LogY ^ 2) 0 6 = q11EdgeS005G022082P02LogH0 := by
  have hBridge1 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge8 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P02LogH0 = N3.frac (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748) (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773) := by simp only [q11EdgeS005G022082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P02LogH1 = N3.frac (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239) (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997) := by simp only [q11EdgeS005G022082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51061471924899628962025 : Int) * (5941830447450663976034336705876144504788504095948336218302167982862680679502780723125732421874280239 : Int) * (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) = (303398608575015878745404074707214228259091799052276761547338948125371375854038421581623111896516865453665157972455538923975 : Int) * 3892947609878877347762409 * 17684995831460625865611756086577513816018072064560043835921549368985556693419392313293029686122421997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH1) = N3.frac (303398608575015878745404074707214228259091799052276761547338948125371375854038421581623111896516865453665157972455538923975) (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 + (303398608575015878745404074707214228259091799052276761547338948125371375854038421581623111896516865453665157972455538923975 : Int) * 1) * (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) = (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748 : Int) * 1 * 68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH1)) = N3.frac (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748) (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748 : Int) * 68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 = (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748 : Int) * 68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P02LogY ^ 2) * q11EdgeS005G022082P02LogH1)) = q11EdgeS005G022082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 0 5 q11EdgeS005G022082P02LogH1 q11EdgeS005G022082P02LogH0 q11EdgeS005G022082P02LogH1_exact hBridge32
theorem q11EdgeS005G022082P02LogP0_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P02LogP0 := by
  have hBridge1 : q11EdgeS005G022082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P02LogP1_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P02LogP1 := by
  have hBridge1 : q11EdgeS005G022082P02LogP1 = N3.frac (51061471924899628962025) (3892947609878877347762409) := by simp only [q11EdgeS005G022082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge10 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (51061471924899628962025 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1 * 3892947609878877347762409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogP0 * (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51061471924899628962025 : Int) * 3892947609878877347762409 = (51061471924899628962025 : Int) * 3892947609878877347762409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P02LogP0 * (q11EdgeS005G022082P02LogY ^ 2)) = q11EdgeS005G022082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 0 q11EdgeS005G022082P02LogP0 q11EdgeS005G022082P02LogP1 q11EdgeS005G022082P02LogP0_exact hBridge19
theorem q11EdgeS005G022082P02LogP2_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P02LogP2 := by
  have hBridge1 : q11EdgeS005G022082P02LogP2 = N3.frac (2607273915137313019749722931641514178892100625) (15155041093261663820924288625670048408079113483281) := by simp only [q11EdgeS005G022082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P02LogP1 = N3.frac (51061471924899628962025) (3892947609878877347762409) := by simp only [q11EdgeS005G022082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge10 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge9.trans hBridge8
  have hInt11 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15155041093261663820924288625670048408079113483281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51061471924899628962025 : Int) * (51061471924899628962025 : Int) * (15155041093261663820924288625670048408079113483281 : Int) = (2607273915137313019749722931641514178892100625 : Int) * 3892947609878877347762409 * 3892947609878877347762409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogP1 * (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (2607273915137313019749722931641514178892100625) (15155041093261663820924288625670048408079113483281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15155041093261663820924288625670048408079113483281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15155041093261663820924288625670048408079113483281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2607273915137313019749722931641514178892100625 : Int) * 15155041093261663820924288625670048408079113483281 = (2607273915137313019749722931641514178892100625 : Int) * 15155041093261663820924288625670048408079113483281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P02LogP1 * (q11EdgeS005G022082P02LogY ^ 2)) = q11EdgeS005G022082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 1 q11EdgeS005G022082P02LogP1 q11EdgeS005G022082P02LogP2 q11EdgeS005G022082P02LogP1_exact hBridge19
theorem q11EdgeS005G022082P02LogP3_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P02LogP3 := by
  have hBridge1 : q11EdgeS005G022082P02LogP3 = N3.frac (133131243818307046488739973828097109044620904918976373149740603765625) (58997781001629162504305143975940464700384075326641050986182122967181783929) := by simp only [q11EdgeS005G022082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P02LogP2 = N3.frac (2607273915137313019749722931641514178892100625) (15155041093261663820924288625670048408079113483281) := by simp only [q11EdgeS005G022082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge10 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge9.trans hBridge8
  have hInt11 : (15155041093261663820924288625670048408079113483281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58997781001629162504305143975940464700384075326641050986182122967181783929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2607273915137313019749722931641514178892100625 : Int) * (51061471924899628962025 : Int) * (58997781001629162504305143975940464700384075326641050986182122967181783929 : Int) = (133131243818307046488739973828097109044620904918976373149740603765625 : Int) * 15155041093261663820924288625670048408079113483281 * 3892947609878877347762409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogP2 * (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (133131243818307046488739973828097109044620904918976373149740603765625) (58997781001629162504305143975940464700384075326641050986182122967181783929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58997781001629162504305143975940464700384075326641050986182122967181783929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58997781001629162504305143975940464700384075326641050986182122967181783929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (133131243818307046488739973828097109044620904918976373149740603765625 : Int) * 58997781001629162504305143975940464700384075326641050986182122967181783929 = (133131243818307046488739973828097109044620904918976373149740603765625 : Int) * 58997781001629162504305143975940464700384075326641050986182122967181783929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P02LogP2 * (q11EdgeS005G022082P02LogY ^ 2)) = q11EdgeS005G022082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 2 q11EdgeS005G022082P02LogP2 q11EdgeS005G022082P02LogP3 q11EdgeS005G022082P02LogP2_exact hBridge19
theorem q11EdgeS005G022082P02LogP4_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P02LogP4 := by
  have hBridge1 : q11EdgeS005G022082P02LogP4 = N3.frac (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625) (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961) := by simp only [q11EdgeS005G022082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P02LogP3 = N3.frac (133131243818307046488739973828097109044620904918976373149740603765625) (58997781001629162504305143975940464700384075326641050986182122967181783929) := by simp only [q11EdgeS005G022082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge10 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge9.trans hBridge8
  have hInt11 : (58997781001629162504305143975940464700384075326641050986182122967181783929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (133131243818307046488739973828097109044620904918976373149740603765625 : Int) * (51061471924899628962025 : Int) * (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 : Int) = (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625 : Int) * 58997781001629162504305143975940464700384075326641050986182122967181783929 * 3892947609878877347762409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogP3 * (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625) (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625 : Int) * 229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 = (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625 : Int) * 229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P02LogP3 * (q11EdgeS005G022082P02LogY ^ 2)) = q11EdgeS005G022082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 3 q11EdgeS005G022082P02LogP3 q11EdgeS005G022082P02LogP4 q11EdgeS005G022082P02LogP3_exact hBridge19
theorem q11EdgeS005G022082P02LogP5_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P02LogP5 := by
  have hBridge1 : q11EdgeS005G022082P02LogP5 = N3.frac (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625) (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049) := by simp only [q11EdgeS005G022082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P02LogP4 = N3.frac (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625) (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961) := by simp only [q11EdgeS005G022082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge10 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge9.trans hBridge8
  have hInt11 : (229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6797877268555452534185519721685283899332573467734501116506702218363469833076166025125390625 : Int) * (51061471924899628962025 : Int) * (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 : Int) = (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625 : Int) * 229675270538449686566386442682824854753481455383896673193786355441370866148303796276532853066524961 * 3892947609878877347762409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogP4 * (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625) (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625 : Int) * 894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 = (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625 : Int) * 894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P02LogP4 * (q11EdgeS005G022082P02LogY ^ 2)) = q11EdgeS005G022082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 4 q11EdgeS005G022082P02LogP4 q11EdgeS005G022082P02LogP5 q11EdgeS005G022082P02LogP4_exact hBridge19
theorem q11EdgeS005G022082P02LogP6_exact : (q11EdgeS005G022082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P02LogP6 := by
  have hBridge1 : q11EdgeS005G022082P02LogP6 = N3.frac (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625) (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041) := by simp only [q11EdgeS005G022082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P02LogP5 = N3.frac (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625) (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049) := by simp only [q11EdgeS005G022082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge10 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge9.trans hBridge8
  have hInt11 : (894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (347109619297257614882512449410664892725744341299466556305703672348518960219501711305610523231920437738441416015625 : Int) * (51061471924899628962025 : Int) * (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 : Int) = (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625 : Int) * 894113795490942242502859937170514706885578708353350666222050003648771100722410805469565142866086486140611657206554695991049 * 3892947609878877347762409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P02LogP5 * (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625) (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625 : Int) * 3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 = (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625 : Int) * 3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P02LogP5 * (q11EdgeS005G022082P02LogY ^ 2)) = q11EdgeS005G022082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02LogY ^ 2) 5 q11EdgeS005G022082P02LogP5 q11EdgeS005G022082P02LogP6 q11EdgeS005G022082P02LogP5_exact hBridge19
def q11EdgeS005G022082P02LogPositive : QI := ⟨((-252957104471 : Rat) / 1099511627776), ((-126478552233 : Rat) / 549755813888)⟩
theorem q11EdgeS005G022082P02LogPositive_exact : logPos q11EdgeS005G022082P02LogArgument q11EdgeS005G022082P02LogK = q11EdgeS005G022082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P02LogArgument q11EdgeS005G022082P02LogK q11EdgeS005G022082P02LogDown q11EdgeS005G022082P02LogUp q11EdgeS005G022082P02LogY q11EdgeS005G022082P02LogH0 q11EdgeS005G022082P02LogP6 q11EdgeS005G022082P02LogPositive
    q11EdgeS005G022082P02LogDown_exact q11EdgeS005G022082P02LogUp_exact q11EdgeS005G022082P02LogY_exact q11EdgeS005G022082P02LogH0_exact q11EdgeS005G022082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P02LogDown = N3.frac (873543771821) (1099511627776) := by simp only [q11EdgeS005G022082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P02LogUp = N3.frac (436771885911) (549755813888) := by simp only [q11EdgeS005G022082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P02LogY = N3.frac (-225967855955) (1973055399597) := by simp only [q11EdgeS005G022082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P02LogH0 = N3.frac (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748) (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773) := by simp only [q11EdgeS005G022082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P02LogP6 = N3.frac (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625) (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041) := by simp only [q11EdgeS005G022082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (873543771821 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1973055399597 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-225967855955 : Int) * 1 < (0 : Int) * 1973055399597 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P02LogY) = N3.frac (225967855955) (1973055399597) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-225967855955) (1973055399597))
  have hInt18 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-225967855955 : Int) * (69150160861377568551465619236836846658448652342260278060645189229080746131479670442738139112585176298280762762877167130234748 : Int) * (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) = (-15625713588788845133305721051844425595552748156239743871926118874080635538902121661615522894777398645438187514149355523443346261399724340 : Int) * 1973055399597 * 68846762252802552672720215162129632430189560543208001299097850280955374755625632021156516000688659432827097604904711591310773 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0) = N3.frac (-15625713588788845133305721051844425595552748156239743871926118874080635538902121661615522894777398645438187514149355523443346261399724340) (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-15625713588788845133305721051844425595552748156239743871926118874080635538902121661615522894777398645438187514149355523443346261399724340 : Int) * (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) = (-31251427177577690266611442103688851191105496312479487743852237748161271077804243323231045789554797290876375028298711046886692522799448680 : Int) * 1 * 135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) = N3.frac (-31251427177577690266611442103688851191105496312479487743852237748161271077804243323231045789554797290876375028298711046886692522799448680) (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6867689227319751784516314859077064861783665191440831508496909538800519471245848838809143798002164548868866930738970001177718575086568450410771941732815472552477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (225967855955 : Int) * (17723928080609518179035898772168917633275523295672554595739409664423097443571888315329687706390232774757266151150657572343907929931640625 : Int) * (6867689227319751784516314859077064861783665191440831508496909538800519471245848838809143798002164548868866930738970001177718575086568450410771941732815472552477 : Int) = (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * 1973055399597 * 3480738163116194945287467053397443419126921063315799798126893374329812280537466503913545863476171795201373546938987896941023905134037840082842677041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) = N3.frac (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875) (6867689227319751784516314859077064861783665191440831508496909538800519471245848838809143798002164548868866930738970001177718575086568450410771941732815472552477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1973055399597 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-225967855955 : Int) * (-225967855955 : Int) * (3892947609878877347762409 : Int) = (51061471924899628962025 : Int) * 1973055399597 * 1973055399597 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) = N3.frac (51061471924899628962025) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P02LogY ^ 2) = (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogY) := pow_two q11EdgeS005G022082P02LogY
  have hBridge39 : (q11EdgeS005G022082P02LogY ^ 2) = N3.frac (51061471924899628962025) (3892947609878877347762409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3892947609878877347762409 - (51061471924899628962025 : Int) * 1) * (3892947609878877347762409 : Int) = (3841886137953977718800384 : Int) * 1 * 3892947609878877347762409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2)) = N3.frac (3841886137953977718800384) (3892947609878877347762409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6867689227319751784516314859077064861783665191440831508496909538800519471245848838809143798002164548868866930738970001177718575086568450410771941732815472552477 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3892947609878877347762409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6777609843826421447741643520211254185016789373115075064176660860957558168245865239042701168952270556264158926542333482562092562296638230108340495306988455985152 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3841886137953977718800384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * 3892947609878877347762409 * (6777609843826421447741643520211254185016789373115075064176660860957558168245865239042701168952270556264158926542333482562092562296638230108340495306988455985152 : Int) = (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * 6867689227319751784516314859077064861783665191440831508496909538800519471245848838809143798002164548868866930738970001177718575086568450410771941732815472552477 * (3841886137953977718800384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))) = N3.frac (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875) (6777609843826421447741643520211254185016789373115075064176660860957558168245865239042701168952270556264158926542333482562092562296638230108340495306988455985152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6777609843826421447741643520211254185016789373115075064176660860957558168245865239042701168952270556264158926542333482562092562296638230108340495306988455985152 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * (3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 : Int) = (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * 1 * 6777609843826421447741643520211254185016789373115075064176660860957558168245865239042701168952270556264158926542333482562092562296638230108340495306988455985152 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2)))) = N3.frac (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875) (3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G022082P02LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P02LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G022082P02LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((436771885911 : Int) * 1099511627776 - (873543771821 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P02LogUp - q11EdgeS005G022082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (873543771821 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (873543771821 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (873543771821 : Int) = (1 : Int) * 1099511627776 * (873543771821 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P02LogUp - q11EdgeS005G022082P02LogDown) / q11EdgeS005G022082P02LogDown) = N3.frac (1) (873543771821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-31251427177577690266611442103688851191105496312479487743852237748161271077804243323231045789554797290876375028298711046886692522799448680 : Int) * 3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 - (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * 135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481) * (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 : Int) = (-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705 : Int) * 135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 * 3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) = N3.frac (-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705) (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P02LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705 : Int) * 1 + (0 : Int) * 37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336) * (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 : Int) = (-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705 : Int) * 37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogK : Rat) * L2.lo)) = N3.frac (-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705) (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-31251427177577690266611442103688851191105496312479487743852237748161271077804243323231045789554797290876375028298711046886692522799448680 : Int) * 3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 + (4005038027475951232482337874523427342684262962903782691736916179767093371303981199525766489972722452665269877732809047810938178832575201746826171875 : Int) * 135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481) * (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) = (-2858676782480884638753926783625932645166792340349940197734726543971859717071209904302922739255375905030982229834600058316697018030049221795570764535805117662485 : Int) * 135838476007662996496815624487695500056062393584037087387479204101694085657385817611238648435819087264422912444254987355901714974525958481 * 3388804921913210723870821760105627092508394686557537532088330430478779084122932619521350584476135278132079463271166741281046281148319115054170247653494227992576 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) = N3.frac (-2858676782480884638753926783625932645166792340349940197734726543971859717071209904302922739255375905030982229834600058316697018030049221795570764535805117662485) (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (873543771821 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2858676782480884638753926783625932645166792340349940197734726543971859717071209904302922739255375905030982229834600058316697018030049221795570764535805117662485 : Int) * 873543771821 + (1 : Int) * 12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112) * (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) = (-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413 : Int) * 12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 * 873543771821 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogUp - q11EdgeS005G022082P02LogDown) / q11EdgeS005G022082P02LogDown)) = N3.frac (-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413) (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P02LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413 : Int) * 1 + (0 : Int) * 12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112) * (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Int) = (-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413 : Int) * 12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogUp - q11EdgeS005G022082P02LogDown) / q11EdgeS005G022082P02LogDown)) + ((q11EdgeS005G022082P02LogK : Rat) * L2.hi)) = N3.frac (-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413) (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 : Nat) := by decide +kernel
  have hInt114 : (-252957104471 : Int) * 37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 ≤ (-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-8576030347530764752866251277992409368739892422588874378388062851133791307168505767077455804155694577872346583462436112260212853141988305321028948045845528768705 : Int) * 1099511627776 < ((-252957104471 : Int)+1) * 37276854141045317962579039361161898017592341552132912852971634735266569925352258814734856429237488059452874095982834154091509092631510265595872724188436507918336 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogK : Rat) * L2.lo))) = N3.frac (-252957104471) 1099511627776 := root129_rdn_cert (-252957104471 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 : Nat) := by decide +kernel
  have hInt118 : ((-252957104466 : Int)-1) * 12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 < (-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-2858676782466660259337755672851851165844790812221400058532192887152530077171857275735270905411700699860194644986794703326710967743640289141103047299289793627413 : Int) * 1099511627776 ≤ (-252957104466 : Int) * 12425618047015105987526346453720632672530780517377637617657211578422189975117419604911618809745829353150958031994278051363836364210503421865290908062812169306112 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogUp - q11EdgeS005G022082P02LogDown) / q11EdgeS005G022082P02LogDown)) + ((q11EdgeS005G022082P02LogK : Rat) * L2.hi))) = N3.frac (-252957104466) 1099511627776 := root129_rup_cert (-252957104466 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P02LogPositive.lo = N3.frac (-252957104471) (1099511627776) := by simp only [q11EdgeS005G022082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P02LogPositive.hi = N3.frac (-126478552233) (549755813888) := by simp only [q11EdgeS005G022082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-252957104471 : Int) * 1099511627776 = (-252957104471 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogK : Rat) * L2.lo))) = q11EdgeS005G022082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-252957104466 : Int) * 549755813888 = (-126478552233 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P02LogY * q11EdgeS005G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P02LogY) * q11EdgeS005G022082P02LogP6) / ((1 : Rat) - (q11EdgeS005G022082P02LogY ^ 2))))) + ((q11EdgeS005G022082P02LogUp - q11EdgeS005G022082P02LogDown) / q11EdgeS005G022082P02LogDown)) + ((q11EdgeS005G022082P02LogK : Rat) * L2.hi))) = q11EdgeS005G022082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P02LogValue : QI := ⟨((-252957104471 : Rat) / 1099511627776), ((-126478552233 : Rat) / 549755813888)⟩
theorem q11EdgeS005G022082P02LogValue_exact : logI q11EdgeS005G022082P02LogArgument = q11EdgeS005G022082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P02LogArgument q11EdgeS005G022082P02LogK q11EdgeS005G022082P02LogPositive q11EdgeS005G022082P02LogValue q11EdgeS005G022082P02LogK_exact q11EdgeS005G022082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P02LogArgument = N3.frac (2579993951750252104143679194681605241294361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (2579993951750252104143679194681605241294361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P02LogPositive.lo = N3.frac (-252957104471) (1099511627776) := by simp only [q11EdgeS005G022082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P02LogPositive.hi = N3.frac (-126478552233) (549755813888) := by simp only [q11EdgeS005G022082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P02LogValue.lo = N3.frac (-252957104471) (1099511627776) := by simp only [q11EdgeS005G022082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P02LogValue.hi = N3.frac (-126478552233) (549755813888) := by simp only [q11EdgeS005G022082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-252957104471 : Int) * 1099511627776 = (-252957104471 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P02LogPositive.lo = q11EdgeS005G022082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-126478552233 : Int) * 549755813888 = (-126478552233 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P02LogPositive.hi = q11EdgeS005G022082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P02AtanMagnitude : Rat := ((372755638151486113019 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082P02AtanReduced : Rat := ((372755638151486113019 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082P02AtanRatio : Rat := ((-71362542681555547924 : Rat) / 6622296019301486113019)
def q11EdgeS005G022082P02AtanDown : Rat := ((-2962112583 : Rat) / 274877906944)
def q11EdgeS005G022082P02AtanUp : Rat := ((-11848450331 : Rat) / 1099511627776)
def q11EdgeS005G022082P02AtanIndex : Nat := 1
theorem q11EdgeS005G022082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P02AtanArgument = q11EdgeS005G022082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P02AtanArgument = N3.frac (-372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-372755638151486113019 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P02AtanArgument) = N3.frac (372755638151486113019) (1562385095287500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-372755638151486113019) (1562385095287500000000))
  have hBridge8 : q11EdgeS005G022082P02AtanMagnitude = N3.frac (372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (372755638151486113019 : Int) * 1562385095287500000000 = (372755638151486113019 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P02AtanArgument) = q11EdgeS005G022082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P02AtanMagnitude = q11EdgeS005G022082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P02AtanMagnitude = N3.frac (372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (372755638151486113019 : Int) * 1 ≤ (1 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P02AtanReduced = N3.frac (372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (372755638151486113019 : Int) * 1562385095287500000000 = (372755638151486113019 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P02AtanMagnitude = q11EdgeS005G022082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P02AtanIndex_exact : atIdx q11EdgeS005G022082P02AtanReduced = q11EdgeS005G022082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P02AtanReduced = N3.frac (372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 1562385095287500000000 ≤ (372755638151486113019 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (372755638151486113019 : Int) * 8 < (3 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G022082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G022082P02AtanIndex]
theorem q11EdgeS005G022082P02AtanRatio_exact : (q11EdgeS005G022082P02AtanReduced - (q11EdgeS005G022082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P02AtanReduced * ((q11EdgeS005G022082P02AtanIndex : Rat) / 4)) = q11EdgeS005G022082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P02AtanReduced = N3.frac (372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G022082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G022082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((372755638151486113019 : Int) * 4 - (1 : Int) * 1562385095287500000000) * (1562385095287500000000 : Int) = (-17840635670388886981 : Int) * 1562385095287500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P02AtanReduced - ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17840635670388886981) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (372755638151486113019 : Int) * (1 : Int) * (6249540381150000000000 : Int) = (372755638151486113019 : Int) * 1562385095287500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P02AtanReduced * ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (372755638151486113019) (6249540381150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6249540381150000000000 + (372755638151486113019 : Int) * 1) * (6249540381150000000000 : Int) = (6622296019301486113019 : Int) * 1 * 6249540381150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P02AtanReduced * ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6622296019301486113019) (6249540381150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6622296019301486113019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6622296019301486113019 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-17840635670388886981 : Int) * 6249540381150000000000 * (6622296019301486113019 : Int) = (-71362542681555547924 : Int) * 1562385095287500000000 * (6622296019301486113019 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P02AtanReduced - ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P02AtanReduced * ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-71362542681555547924) (6622296019301486113019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P02AtanRatio = N3.frac (-71362542681555547924) (6622296019301486113019) := by simp only [q11EdgeS005G022082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6622296019301486113019 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6622296019301486113019 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-71362542681555547924 : Int) * 6622296019301486113019 = (-71362542681555547924 : Int) * 6622296019301486113019 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P02AtanReduced - ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P02AtanReduced * ((q11EdgeS005G022082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P02AtanDown_exact : rdn q11EdgeS005G022082P02AtanRatio = q11EdgeS005G022082P02AtanDown := by
  have hBridge1 : q11EdgeS005G022082P02AtanRatio = N3.frac (-71362542681555547924) (6622296019301486113019) := by simp only [q11EdgeS005G022082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6622296019301486113019 : Nat) := by decide +kernel
  have hInt3 : (-11848450332 : Int) * 6622296019301486113019 ≤ (-71362542681555547924 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-71362542681555547924 : Int) * 1099511627776 < ((-11848450332 : Int)+1) * 6622296019301486113019 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P02AtanRatio) = N3.frac (-11848450332) 1099511627776 := root129_rdn_cert (-11848450332 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11848450332 : Int) * 274877906944 = (-2962112583 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P02AtanRatio) = q11EdgeS005G022082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P02AtanUp_exact : rup q11EdgeS005G022082P02AtanRatio = q11EdgeS005G022082P02AtanUp := by
  have hBridge1 : q11EdgeS005G022082P02AtanRatio = N3.frac (-71362542681555547924) (6622296019301486113019) := by simp only [q11EdgeS005G022082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6622296019301486113019 : Nat) := by decide +kernel
  have hInt3 : ((-11848450331 : Int)-1) * 6622296019301486113019 < (-71362542681555547924 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-71362542681555547924 : Int) * 1099511627776 ≤ (-11848450331 : Int) * 6622296019301486113019 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P02AtanRatio) = N3.frac (-11848450331) 1099511627776 := root129_rup_cert (-11848450331 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P02AtanUp = N3.frac (-11848450331) (1099511627776) := by simp only [q11EdgeS005G022082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11848450331 : Int) * 1099511627776 = (-11848450331 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P02AtanRatio) = q11EdgeS005G022082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P02AtanH0 : Rat := ((948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G022082P02AtanH1 : Rat := ((12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G022082P02AtanH2 : Rat := ((33211899520221409314041918975940907082348547202169963977777878998195117 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G022082P02AtanH3 : Rat := ((62793227086052388224407115822237236728844993191 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G022082P02AtanH4 : Rat := ((831057533986468255223495 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G022082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P02AtanP1 : Rat := ((8774110954366931889 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G022082P02AtanP2 : Rat := ((76985023039541792329428263223165108321 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G022082P02AtanP3 : Rat := ((675475133973434275147037292457451146384347849989114148369 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G022082P02AtanP4 : Rat := ((5926693772398780585448070182794471828885621966003859506590418417923663439041 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G022082P02AtanP5 : Rat := ((52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G022082P02AtanP6 : Rat := ((456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G022082P02AtanH6_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 6 0 = q11EdgeS005G022082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P02AtanH5_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 5 1 = q11EdgeS005G022082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8774110954366931889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH6)) = q11EdgeS005G022082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P02AtanDown ^ 2) 5 0 q11EdgeS005G022082P02AtanH6 q11EdgeS005G022082P02AtanH5 q11EdgeS005G022082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7ab23e546cf1ee2f : q11EdgeS005G022082P02AtanH4 = N3.frac (831057533986468255223495) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanH4_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 4 2 = q11EdgeS005G022082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH4 = N3.frac (831057533986468255223495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ab23e546cf1ee2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8774110954366931889 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-8774110954366931889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH5) = N3.frac (-8774110954366931889) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-8774110954366931889 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831057533986468255223495 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH5)) = N3.frac (831057533986468255223495) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831057533986468255223495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831057533986468255223495 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH5)) = q11EdgeS005G022082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P02AtanDown ^ 2) 4 1 q11EdgeS005G022082P02AtanH5 q11EdgeS005G022082P02AtanH4 q11EdgeS005G022082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_391648dd40d218aa : q11EdgeS005G022082P02AtanH3 = N3.frac (62793227086052388224407115822237236728844993191) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanH3_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 3 3 = q11EdgeS005G022082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH3 = N3.frac (62793227086052388224407115822237236728844993191) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_391648dd40d218aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P02AtanH4 = N3.frac (831057533986468255223495) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ab23e546cf1ee2f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8774110954366931889 : Int) * (831057533986468255223495 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-810199001406648879638119077221324570836895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH4) = N3.frac (-810199001406648879638119077221324570836895) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-810199001406648879638119077221324570836895 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62793227086052388224407115822237236728844993191 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH4)) = N3.frac (62793227086052388224407115822237236728844993191) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62793227086052388224407115822237236728844993191 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62793227086052388224407115822237236728844993191 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH4)) = q11EdgeS005G022082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P02AtanDown ^ 2) 3 2 q11EdgeS005G022082P02AtanH4 q11EdgeS005G022082P02AtanH3 q11EdgeS005G022082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9c2bc41cdc358b0 : q11EdgeS005G022082P02AtanH2 = N3.frac (33211899520221409314041918975940907082348547202169963977777878998195117) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanH2_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 2 4 = q11EdgeS005G022082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH2 = N3.frac (33211899520221409314041918975940907082348547202169963977777878998195117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c9c2bc41cdc358b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P02AtanH3 = N3.frac (62793227086052388224407115822237236728844993191) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_391648dd40d218aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8774110954366931889 : Int) * (62793227086052388224407115822237236728844993191 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-550954741635782597568722253455581514482945280004263788353765767799 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH3) = N3.frac (-550954741635782597568722253455581514482945280004263788353765767799) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-550954741635782597568722253455581514482945280004263788353765767799 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33211899520221409314041918975940907082348547202169963977777878998195117 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH3)) = N3.frac (33211899520221409314041918975940907082348547202169963977777878998195117) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33211899520221409314041918975940907082348547202169963977777878998195117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33211899520221409314041918975940907082348547202169963977777878998195117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH3)) = q11EdgeS005G022082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P02AtanDown ^ 2) 2 3 q11EdgeS005G022082P02AtanH3 q11EdgeS005G022082P02AtanH2 q11EdgeS005G022082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04d5943145902710 : q11EdgeS005G022082P02AtanH1 = N3.frac (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanH1_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 1 5 = q11EdgeS005G022082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH1 = N3.frac (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_04d5943145902710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P02AtanH2 = N3.frac (33211899520221409314041918975940907082348547202169963977777878998195117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c9c2bc41cdc358b0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8774110954366931889 : Int) * (33211899520221409314041918975940907082348547202169963977777878998195117 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-291404891395708516995885862719827170842957510640645164488504190478378313462232779871386013 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH2) = N3.frac (-291404891395708516995885862719827170842957510640645164488504190478378313462232779871386013) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-291404891395708516995885862719827170842957510640645164488504190478378313462232779871386013 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH2)) = N3.frac (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH2)) = q11EdgeS005G022082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P02AtanDown ^ 2) 1 4 q11EdgeS005G022082P02AtanH2 q11EdgeS005G022082P02AtanH1 q11EdgeS005G022082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_270b265213a0968d : q11EdgeS005G022082P02AtanH0 = N3.frac (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanH0_exact : hsum (-q11EdgeS005G022082P02AtanDown ^ 2) 0 6 = q11EdgeS005G022082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge8 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (-8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P02AtanH0 = N3.frac (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_270b265213a0968d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P02AtanH1 = N3.frac (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_04d5943145902710
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8774110954366931889 : Int) * (12547267399546247165862637783013609990564516432450245368425159655451553671601767411750113678121 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-36697038779243271472096815748901621515179972100073936379339156164548695891273804636634207635359602081770558833523 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH1) = N3.frac (-36697038779243271472096815748901621515179972100073936379339156164548695891273804636634207635359602081770558833523) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-36697038779243271472096815748901621515179972100073936379339156164548695891273804636634207635359602081770558833523 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH1)) = N3.frac (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P02AtanDown ^ 2)) * q11EdgeS005G022082P02AtanH1)) = q11EdgeS005G022082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P02AtanDown ^ 2) 0 5 q11EdgeS005G022082P02AtanH1 q11EdgeS005G022082P02AtanH0 q11EdgeS005G022082P02AtanH1_exact hBridge33
theorem q11EdgeS005G022082P02AtanP0_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db21643084838986 : q11EdgeS005G022082P02AtanP1 = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanP1_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP1 = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db21643084838986
  have hBridge2 : q11EdgeS005G022082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge10 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8774110954366931889 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P02AtanP0 * (q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8774110954366931889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (8774110954366931889 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P02AtanP0 * (q11EdgeS005G022082P02AtanDown ^ 2)) = q11EdgeS005G022082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02AtanDown ^ 2) 0 q11EdgeS005G022082P02AtanP0 q11EdgeS005G022082P02AtanP1 q11EdgeS005G022082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd2e01885a99e426 : q11EdgeS005G022082P02AtanP2 = N3.frac (76985023039541792329428263223165108321) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanP2_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP2 = N3.frac (76985023039541792329428263223165108321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fd2e01885a99e426
  have hBridge2 : q11EdgeS005G022082P02AtanP1 = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db21643084838986
  have hBridge3 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge10 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8774110954366931889 : Int) * (8774110954366931889 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (76985023039541792329428263223165108321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P02AtanP1 * (q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (76985023039541792329428263223165108321) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76985023039541792329428263223165108321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (76985023039541792329428263223165108321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P02AtanP1 * (q11EdgeS005G022082P02AtanDown ^ 2)) = q11EdgeS005G022082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02AtanDown ^ 2) 1 q11EdgeS005G022082P02AtanP1 q11EdgeS005G022082P02AtanP2 q11EdgeS005G022082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31ca90087e700c2c : q11EdgeS005G022082P02AtanP3 = N3.frac (675475133973434275147037292457451146384347849989114148369) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanP3_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP3 = N3.frac (675475133973434275147037292457451146384347849989114148369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_31ca90087e700c2c
  have hBridge2 : q11EdgeS005G022082P02AtanP2 = N3.frac (76985023039541792329428263223165108321) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fd2e01885a99e426
  have hBridge3 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge10 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76985023039541792329428263223165108321 : Int) * (8774110954366931889 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (675475133973434275147037292457451146384347849989114148369 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P02AtanP2 * (q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (675475133973434275147037292457451146384347849989114148369) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (675475133973434275147037292457451146384347849989114148369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (675475133973434275147037292457451146384347849989114148369 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P02AtanP2 * (q11EdgeS005G022082P02AtanDown ^ 2)) = q11EdgeS005G022082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02AtanDown ^ 2) 2 q11EdgeS005G022082P02AtanP2 q11EdgeS005G022082P02AtanP3 q11EdgeS005G022082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf8f9097f870fdb8 : q11EdgeS005G022082P02AtanP4 = N3.frac (5926693772398780585448070182794471828885621966003859506590418417923663439041) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanP4_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP4 = N3.frac (5926693772398780585448070182794471828885621966003859506590418417923663439041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cf8f9097f870fdb8
  have hBridge2 : q11EdgeS005G022082P02AtanP3 = N3.frac (675475133973434275147037292457451146384347849989114148369) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_31ca90087e700c2c
  have hBridge3 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge10 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (675475133973434275147037292457451146384347849989114148369 : Int) * (8774110954366931889 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5926693772398780585448070182794471828885621966003859506590418417923663439041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P02AtanP3 * (q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (5926693772398780585448070182794471828885621966003859506590418417923663439041) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5926693772398780585448070182794471828885621966003859506590418417923663439041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5926693772398780585448070182794471828885621966003859506590418417923663439041 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P02AtanP3 * (q11EdgeS005G022082P02AtanDown ^ 2)) = q11EdgeS005G022082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02AtanDown ^ 2) 3 q11EdgeS005G022082P02AtanP3 q11EdgeS005G022082P02AtanP4 q11EdgeS005G022082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_360a32a3a925337b : q11EdgeS005G022082P02AtanP5 = N3.frac (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanP5_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP5 = N3.frac (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_360a32a3a925337b
  have hBridge2 : q11EdgeS005G022082P02AtanP4 = N3.frac (5926693772398780585448070182794471828885621966003859506590418417923663439041) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cf8f9097f870fdb8
  have hBridge3 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge10 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5926693772398780585448070182794471828885621966003859506590418417923663439041 : Int) * (8774110954366931889 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P02AtanP4 * (q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P02AtanP4 * (q11EdgeS005G022082P02AtanDown ^ 2)) = q11EdgeS005G022082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02AtanDown ^ 2) 4 q11EdgeS005G022082P02AtanP4 q11EdgeS005G022082P02AtanP5 q11EdgeS005G022082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7decfedc3cb9b0d : q11EdgeS005G022082P02AtanP6 = N3.frac (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanP6_exact : (q11EdgeS005G022082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P02AtanP6 = N3.frac (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d7decfedc3cb9b0d
  have hBridge2 : q11EdgeS005G022082P02AtanP5 = N3.frac (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_360a32a3a925337b
  have hBridge3 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2962112583 : Int) * (-2962112583 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (8774110954366931889 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P02AtanDown ^ 2) = (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanDown) := pow_two q11EdgeS005G022082P02AtanDown
  have hBridge10 : (q11EdgeS005G022082P02AtanDown ^ 2) = N3.frac (8774110954366931889) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52001468751582416532453266210532743908047100151947765335977715382191195495688070638601550478449 : Int) * (8774110954366931889 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P02AtanP5 * (q11EdgeS005G022082P02AtanDown ^ 2)) = N3.frac (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P02AtanP5 * (q11EdgeS005G022082P02AtanDown ^ 2)) = q11EdgeS005G022082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P02AtanDown ^ 2) 5 q11EdgeS005G022082P02AtanP5 q11EdgeS005G022082P02AtanP6 q11EdgeS005G022082P02AtanP5_exact hBridge19
def q11EdgeS005G022082P02AtanSeries : QI := ⟨((-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583 : Rat) / (5005 * 2 ^ 494)), ((-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G022082P02AtanShifted : QI := ⟨((5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Rat) / (477313995361328125 * 2 ^ 494)), ((5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G022082P02AtanPositive : QI := ⟨((5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Rat) / (477313995361328125 * 2 ^ 494)), ((5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G022082P02AtanValue : QI := ⟨((-128754448467 : Rat) / 549755813888), ((-64377224233 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2bc2c5a092522ab0 : q11EdgeS005G022082P02AtanSeries.lo = N3.frac (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b661d348c487ca95 : q11EdgeS005G022082P02AtanSeries.hi = N3.frac (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanSeries_exact : atser q11EdgeS005G022082P02AtanRatio = q11EdgeS005G022082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P02AtanRatio q11EdgeS005G022082P02AtanDown q11EdgeS005G022082P02AtanUp q11EdgeS005G022082P02AtanH0 q11EdgeS005G022082P02AtanP6 q11EdgeS005G022082P02AtanSeries
    q11EdgeS005G022082P02AtanDown_exact q11EdgeS005G022082P02AtanUp_exact q11EdgeS005G022082P02AtanH0_exact q11EdgeS005G022082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P02AtanDown = N3.frac (-2962112583) (274877906944) := by simp only [q11EdgeS005G022082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P02AtanUp = N3.frac (-11848450331) (1099511627776) := by simp only [q11EdgeS005G022082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P02AtanH0 = N3.frac (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_270b265213a0968d
  have hBridge7 : q11EdgeS005G022082P02AtanP6 = N3.frac (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d7decfedc3cb9b0d
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2962112583 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-2962112583 : Int) * (948074077061962912773992305593956805563216046223474736511126470883498131430760356532519147550532923004827715457924237 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-2808302153281352014607174043545040742517286652466064147002217238908392942168043045342541215647867199588370345705060989478374171 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanH0) = N3.frac (-2808302153281352014607174043545040742517286652466064147002217238908392942168043045342541215647867199588370345705060989478374171) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G022082P02AtanDown) = N3.frac (2962112583) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2962112583) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2962112583 : Int) * (456266656616428982890981507388351325274123481609672917029949943398837087688163932679680754408530815065732145360161 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) = N3.frac (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) / (13 : Rat)) = N3.frac (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-2808302153281352014607174043545040742517286652466064147002217238908392942168043045342541215647867199588370345705060989478374171 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanH0) - (((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) / (13 : Rat))) = N3.frac (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-2808302153281352014607174043545040742517286652466064147002217238908392942168043045342541215647867199588370345705060989478374171 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1351513204766864494747268040255342928219207089171781242048729715201833125008184765157247271056441849849451159878917965005863 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-2758461048184713995892576895096548052388504499398597318390583739921235268420197165041305319605363944882886507205862581367030977826766076402651376714073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanH0) + (((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) / (13 : Rat))) = N3.frac (-2758461048184713995892576895096548052388504499398597318390583739921235268420197165041305319605363944882886507205862581367030977826766076402651376714073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11848450331 : Int) * 274877906944 - (-2962112583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G022082P02AtanUp - q11EdgeS005G022082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2758461048184713995892576895096548052388504499398597318390583739921235268420197165041305319605363944882886507205862581367030977826766076402651376714073 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanH0) + (((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P02AtanUp - q11EdgeS005G022082P02AtanDown)) = N3.frac (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G022082P02AtanSeries.lo = N3.frac (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bc2c5a092522ab0
  have hBridge53 : q11EdgeS005G022082P02AtanSeries.hi = N3.frac (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b661d348c487ca95
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanH0) - (((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) / (13 : Rat))) = q11EdgeS005G022082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G022082P02AtanDown * q11EdgeS005G022082P02AtanH0) + (((-q11EdgeS005G022082P02AtanDown) * q11EdgeS005G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P02AtanUp - q11EdgeS005G022082P02AtanDown)) = q11EdgeS005G022082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8d438c221994408b : q11EdgeS005G022082P02AtanShifted.lo = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f203f629512ca47 : q11EdgeS005G022082P02AtanShifted.hi = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanShifted_exact : atanS q11EdgeS005G022082P02AtanReduced = q11EdgeS005G022082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P02AtanReduced q11EdgeS005G022082P02AtanRatio q11EdgeS005G022082P02AtanIndex q11EdgeS005G022082P02AtanSeries q11EdgeS005G022082P02AtanShifted
    q11EdgeS005G022082P02AtanIndex_exact q11EdgeS005G022082P02AtanRatio_exact q11EdgeS005G022082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P02AtanSeries.lo = N3.frac (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bc2c5a092522ab0
  have hBridge9 : q11EdgeS005G022082P02AtanSeries.hi = N3.frac (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b661d348c487ca95
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-2758461048184713995892577935761715722874165454794988315004638468710693930691753542563186025016870201185155678286261294827255361904159183169484431228583 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G022082P02AtanSeries.lo) = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-2758461047951893015726208095915788650245818886954438917735222018851868327818654788272821696805518427518253761885439130446111795711096272808973530104153 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G022082P02AtanSeries.hi) = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P02AtanShifted.lo = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d438c221994408b
  have hBridge21 : q11EdgeS005G022082P02AtanShifted.hi = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f203f629512ca47
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G022082P02AtanSeries.lo) = q11EdgeS005G022082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G022082P02AtanSeries.hi) = q11EdgeS005G022082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_948e3645d024b7f0 : q11EdgeS005G022082P02AtanPositive.lo = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e59716d8a7c68b40 : q11EdgeS005G022082P02AtanPositive.hi = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P02AtanPositive_exact : atanP q11EdgeS005G022082P02AtanMagnitude = q11EdgeS005G022082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P02AtanMagnitude q11EdgeS005G022082P02AtanReduced q11EdgeS005G022082P02AtanShifted q11EdgeS005G022082P02AtanPositive
    q11EdgeS005G022082P02AtanReduced_exact q11EdgeS005G022082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P02AtanMagnitude = N3.frac (372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (372755638151486113019 : Int) * 1 ≤ (1 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P02AtanShifted.lo = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d438c221994408b
  have hBridge10 : q11EdgeS005G022082P02AtanShifted.hi = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f203f629512ca47
  have hBridge11 : q11EdgeS005G022082P02AtanPositive.lo = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_948e3645d024b7f0
  have hBridge12 : q11EdgeS005G022082P02AtanPositive.hi = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e59716d8a7c68b40
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P02AtanShifted.lo = q11EdgeS005G022082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P02AtanShifted.hi = q11EdgeS005G022082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P02AtanValue_exact : atanI q11EdgeS005G022082P02AtanArgument = q11EdgeS005G022082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P02AtanArgument q11EdgeS005G022082P02AtanMagnitude q11EdgeS005G022082P02AtanPositive q11EdgeS005G022082P02AtanValue
    q11EdgeS005G022082P02AtanMagnitude_exact q11EdgeS005G022082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P02AtanArgument = N3.frac (-372755638151486113019) (1562385095287500000000) := by simp only [q11EdgeS005G022082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-372755638151486113019 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P02AtanPositive.lo = N3.frac (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_948e3645d024b7f0
  have hBridge10 : q11EdgeS005G022082P02AtanPositive.hi = N3.frac (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e59716d8a7c68b40
  have hBridge11 : (-q11EdgeS005G022082P02AtanPositive.hi) = N3.frac (-5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-257508896934 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14246740513866843033088044286449761836659395859822179716024335883287552005424703079198955321943410760568818977881237102890779827284136844414828407428968956855259758592 rfl
  have hInt14 : (-5717608812866063478094646896212397387218375816148636512485804317959390871809388276920854362694120548226686291881395803800219880452102377910379296828218564515346798583 : Int) * 1099511627776 < ((-257508896934 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10166308696026189963888352799667109038765188052737477487178915027532737920814245246898125999670303795142015069404138127721278170020297324269518984571031043144740241407 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P02AtanPositive.hi)) = N3.frac (-257508896934) 1099511627776 := root129_rdn_cert (-257508896934 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P02AtanPositive.lo) = N3.frac (-5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-257508896932 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14246740567551815106230088597861400126048212320807465591189819592698642037725004511370995837898935283909116438878949038903125407016441088254546249494489287475620478975 rfl
  have hInt19 : (-5717608812843859939135301213151543141843210161121247837065920530816375133789137976052662619338820560122189013736686158389632146550850670574259045396175499705810135049 : Int) * 1099511627776 ≤ (-257508896932 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10166308642341217890746308488255470749376371591752191612013431318121647888513943814726085483714779271801717608406426191708932590287993080429801142505510712524379521024 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P02AtanPositive.lo)) = N3.frac (-257508896932) 1099511627776 := root129_rup_cert (-257508896932 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P02AtanValue.lo = N3.frac (-128754448467) (549755813888) := by simp only [q11EdgeS005G022082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P02AtanValue.hi = N3.frac (-64377224233) (274877906944) := by simp only [q11EdgeS005G022082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-257508896934 : Int) * 549755813888 = (-128754448467 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P02AtanPositive.hi)) = q11EdgeS005G022082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-257508896932 : Int) * 274877906944 = (-64377224233 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P02AtanPositive.lo)) = q11EdgeS005G022082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P02 : EV := ⟨⟨((7583956993 : Rat) / 274877906944), ((3791978497 : Rat) / 137438953472)⟩, ⟨((-252957104471 : Rat) / 2199023255552), ((-126478552233 : Rat) / 1099511627776)⟩, ⟨((-128754448467 : Rat) / 549755813888), ((-64377224233 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G022082P02AtU_exact : edge q11EdgeS005G022082P02U q11EdgeS005G022082Y = q11EdgeS005G022082P02 := by
  refine q11Edge082_exact q11EdgeS005G022082P02U q11EdgeS005G022082Y q11EdgeS005G022082P02LogArgument q11EdgeS005G022082P02AtanArgument q11EdgeS005G022082P02LogValue q11EdgeS005G022082P02AtanValue q11EdgeS005G022082P02
    q11EdgeS005G022082P02LogArgument_exact q11EdgeS005G022082P02AtanArgument_exact q11EdgeS005G022082P02LogValue_exact q11EdgeS005G022082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P02U = N3.frac (-372755638151486113019) (1802050350894318845000) := by simp only [q11EdgeS005G022082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-372755638151486113019 : Int) * 1 < (0 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P02LogValue.lo = N3.frac (-252957104471) (1099511627776) := by simp only [q11EdgeS005G022082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P02LogValue.hi = N3.frac (-126478552233) (549755813888) := by simp only [q11EdgeS005G022082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-252957104471 : Int) * (2199023255552 : Int) = (-252957104471 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) = N3.frac (-252957104471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-126478552233 : Int) * (1099511627776 : Int) = (-126478552233 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) = N3.frac (-126478552233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P02AtanValue.lo = N3.frac (-128754448467) (549755813888) := by simp only [q11EdgeS005G022082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P02AtanValue.hi = N3.frac (-64377224233) (274877906944) := by simp only [q11EdgeS005G022082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-126478552233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1225990180009 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) - (1 : Rat)) = N3.frac (-1225990180009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-372755638151486113019 : Int) * (-1225990180009 : Int) * (1981375314646124490616702238720000 : Int) = (456994751916710127711027528437171 : Int) * 1802050350894318845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) - (1 : Rat))) = N3.frac (456994751916710127711027528437171) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-128754448467 : Int) * (6191797858269139033177194496 : Int) = (-1257275195230020645620390625 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.lo) = N3.frac (-1257275195230020645620390625) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((456994751916710127711027528437171 : Int) * 6191797858269139033177194496 + (-1257275195230020645620390625 : Int) * 1981375314646124490616702238720000) * (1981375314646124490616702238720000 : Int) = (54666689443103521112502528437171 : Int) * 1981375314646124490616702238720000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.lo)) = N3.frac (54666689443103521112502528437171) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-252957104471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2451980360023 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2451980360023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-372755638151486113019 : Int) * (-2451980360023 : Int) * (3962750629292248981233404477440000 : Int) = (913989503835284033612812487439437 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) - (1 : Rat))) = N3.frac (913989503835284033612812487439437) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3095898929134569516588597248 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-64377224233 : Int) * (3095898929134569516588597248 : Int) = (-628637597610127869387421875 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.hi) = N3.frac (-628637597610127869387421875) (3095898929134569516588597248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3095898929134569516588597248 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((913989503835284033612812487439437 : Int) * 3095898929134569516588597248 + (-628637597610127869387421875 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (109333378894320360796912487439437 : Int) * 3962750629292248981233404477440000 * 3095898929134569516588597248 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.hi)) = N3.frac (109333378894320360796912487439437) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1981375314646124490616702238720000 : Nat) := by decide +kernel
  have hInt79 : (30335827972 : Int) * 1981375314646124490616702238720000 ≤ (54666689443103521112502528437171 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (54666689443103521112502528437171 : Int) * 1099511627776 < ((30335827972 : Int)+1) * 1981375314646124490616702238720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.lo))) = N3.frac (30335827972) 1099511627776 := root129_rdn_cert (30335827972 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((30335827976 : Int)-1) * 3962750629292248981233404477440000 < (109333378894320360796912487439437 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (109333378894320360796912487439437 : Int) * 1099511627776 ≤ (30335827976 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.hi))) = N3.frac (30335827976) 1099511627776 := root129_rup_cert (30335827976 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P02.g.lo = N3.frac (7583956993) (274877906944) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (30335827972 : Int) * 274877906944 = (7583956993 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.lo))) = q11EdgeS005G022082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P02.g.hi = N3.frac (3791978497) (137438953472) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (30335827976 : Int) * 137438953472 = (3791978497 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P02AtanValue.hi))) = q11EdgeS005G022082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P02.l.lo = N3.frac (-252957104471) (2199023255552) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-252957104471 : Int) * 2199023255552 = (-252957104471 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.lo) = q11EdgeS005G022082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P02.l.hi = N3.frac (-126478552233) (1099511627776) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-126478552233 : Int) * 1099511627776 = (-126478552233 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P02LogValue.hi) = q11EdgeS005G022082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P02.a.lo = N3.frac (-128754448467) (549755813888) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-128754448467 : Int) * 549755813888 = (-128754448467 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P02AtanValue.lo = q11EdgeS005G022082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P02.a.hi = N3.frac (-64377224233) (274877906944) := by simp only [q11EdgeS005G022082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-64377224233 : Int) * 274877906944 = (-64377224233 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P02AtanValue.hi = q11EdgeS005G022082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P02_exact : edge (q11EdgeS005G022082X - pinnedEdge 2) q11EdgeS005G022082Y = q11EdgeS005G022082P02 := by
  rw [q11EdgeS005G022082P02U_exact]
  exact q11EdgeS005G022082P02AtU_exact

end Li2Lean.P0.Q11Data
end
