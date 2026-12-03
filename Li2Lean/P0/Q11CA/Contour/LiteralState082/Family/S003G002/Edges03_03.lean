/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS003G002082P03U : Rat := ((2218145275053622405071 : Rat) / 1261100006380776051250)
def q11EdgeS003G002082P03LogArgument : Rat := ((4992930390569494806837780991375598406515041 : Rat) / 1590373226093593397177053016205542626562500)
def q11EdgeS003G002082P03AtanArgument : Rat := ((2218145275053622405071 : Rat) / 269744192387500000000)
theorem q11EdgeS003G002082P03U_exact : q11EdgeS003G002082X - pinnedEdge 3 = q11EdgeS003G002082P03U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (20 : Int) * 5044400025523104205000) * (1261100006380776051250 : Int) = (2218145275053622405071 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 3) = N3.frac (2218145275053622405071) (1261100006380776051250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P03U = N3.frac (2218145275053622405071) (1261100006380776051250) := rfl
  have hInt9 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2218145275053622405071 : Int) * 1261100006380776051250 = (2218145275053622405071 : Int) * 1261100006380776051250 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 3) = q11EdgeS003G002082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P03LogArgument_exact : q11EdgeS003G002082P03U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P03LogArgument := by
  have hBridge1 : q11EdgeS003G002082P03U = N3.frac (2218145275053622405071) (1261100006380776051250) := rfl
  have hInt2 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218145275053622405071 : Int) * (2218145275053622405071 : Int) * (1590373226093593397177053016205542626562500 : Int) = (4920168461242710193887624741375598406515041 : Int) * 1261100006380776051250 * 1261100006380776051250 := rfl
  have hBridge6 : (q11EdgeS003G002082P03U * q11EdgeS003G002082P03U) = N3.frac (4920168461242710193887624741375598406515041) (1590373226093593397177053016205542626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03U ^ 2) = (q11EdgeS003G002082P03U * q11EdgeS003G002082P03U) := pow_two q11EdgeS003G002082P03U
  have hBridge8 : (q11EdgeS003G002082P03U ^ 2) = N3.frac (4920168461242710193887624741375598406515041) (1590373226093593397177053016205542626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4920168461242710193887624741375598406515041 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 1590373226093593397177053016205542626562500) * (1590373226093593397177053016205542626562500 : Int) = (4992930390569494806837780991375598406515041 : Int) * 1590373226093593397177053016205542626562500 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P03U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (4992930390569494806837780991375598406515041) (1590373226093593397177053016205542626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P03LogArgument = N3.frac (4992930390569494806837780991375598406515041) (1590373226093593397177053016205542626562500) := rfl
  have hInt23 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4992930390569494806837780991375598406515041 : Int) * 1590373226093593397177053016205542626562500 = (4992930390569494806837780991375598406515041 : Int) * 1590373226093593397177053016205542626562500 := rfl
  have hBridge26 : ((q11EdgeS003G002082P03U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P03AtanArgument_exact : q11EdgeS003G002082P03U / q11EdgeS003G002082Y = q11EdgeS003G002082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P03U = N3.frac (2218145275053622405071) (1261100006380776051250) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269744192387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2218145275053622405071 : Int) * 1008880005104620841 * (269744192387500000000 : Int) = (2218145275053622405071 : Int) * 1261100006380776051250 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P03U / q11EdgeS003G002082Y) = N3.frac (2218145275053622405071) (269744192387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P03AtanArgument = N3.frac (2218145275053622405071) (269744192387500000000) := rfl
  have hInt10 : (269744192387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (269744192387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2218145275053622405071 : Int) * 269744192387500000000 = (2218145275053622405071 : Int) * 269744192387500000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P03U / q11EdgeS003G002082Y) = q11EdgeS003G002082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P03LogK : Int := 2
def q11EdgeS003G002082P03LogDown : Rat := ((862971177305 : Rat) / 1099511627776)
def q11EdgeS003G002082P03LogUp : Rat := ((431485588653 : Rat) / 549755813888)
def q11EdgeS003G002082P03LogY : Rat := ((-236540450471 : Rat) / 1962482805081)
theorem q11EdgeS003G002082P03LogK_exact : logRed q11EdgeS003G002082P03LogArgument = q11EdgeS003G002082P03LogK := by
  have hBridge1 : q11EdgeS003G002082P03LogArgument = N3.frac (4992930390569494806837780991375598406515041) (1590373226093593397177053016205542626562500) := rfl
  have hInt2 : (1590373226093593397177053016205542626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-101604657605262598219573433499145428404939 : Int) * 4992930390569494806837780991375598406515041 + (318984861199410495250561036064838741781419 : Int) * 1590373226093593397177053016205542626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P03LogArgument.num = (4992930390569494806837780991375598406515041 : Int) ∧ q11EdgeS003G002082P03LogArgument.den = (1590373226093593397177053016205542626562500 : Nat) := N3.canonical hInt2 (-101604657605262598219573433499145428404939) (318984861199410495250561036064838741781419) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4992930390569494806837780991375598406515041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4992930390569494806837780991375598406515041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4992930390569494806837780991375598406515041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1590373226093593397177053016205542626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1590373226093593397177053016205542626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1590373226093593397177053016205542626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3180746452187186794354106032411085253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4992930390569494806837780991375598406515041 : Int) * 1 * (3180746452187186794354106032411085253125000 : Int) = (4992930390569494806837780991375598406515041 : Int) * 1590373226093593397177053016205542626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P03LogArgument / pow2z (1 : Int)) = N3.frac (4992930390569494806837780991375598406515041) (3180746452187186794354106032411085253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3180746452187186794354106032411085253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3180746452187186794354106032411085253124999 rfl
  have hInt41 : (4 : Int) * 3180746452187186794354106032411085253125000 < (4992930390569494806837780991375598406515041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255805362959737243096918844482454207045122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4992930390569494806837780991375598406515041 : Int) - (Nat.log2 1590373226093593397177053016205542626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G002082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G002082P03LogDown_exact : rdn (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK) = q11EdgeS003G002082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogArgument = N3.frac (4992930390569494806837780991375598406515041) (1590373226093593397177053016205542626562500) := rfl
  have hInt10 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992930390569494806837780991375598406515041 : Int) * 1 * (6361492904374373588708212064822170506250000 : Int) = (4992930390569494806837780991375598406515041 : Int) * 1590373226093593397177053016205542626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK) = N3.frac (4992930390569494806837780991375598406515041) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6361492904374373588708212064822170506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (862971177305 : Int) * 6361492904374373588708212064822170506250000 ≤ (4992930390569494806837780991375598406515041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1967714396763653301981764109414132681128816 rfl
  have hInt18 : (4992930390569494806837780991375598406515041 : Int) * 1099511627776 < ((862971177305 : Int)+1) * 6361492904374373588708212064822170506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4393778507610720286726447955408037825121183 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK)) = N3.frac (862971177305) 1099511627776 := root129_rdn_cert (862971177305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P03LogDown = N3.frac (862971177305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862971177305 : Int) * 1099511627776 = (862971177305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK)) = q11EdgeS003G002082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P03LogUp_exact : rup (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK) = q11EdgeS003G002082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogArgument = N3.frac (4992930390569494806837780991375598406515041) (1590373226093593397177053016205542626562500) := rfl
  have hInt10 : (1590373226093593397177053016205542626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992930390569494806837780991375598406515041 : Int) * 1 * (6361492904374373588708212064822170506250000 : Int) = (4992930390569494806837780991375598406515041 : Int) * 1590373226093593397177053016205542626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK) = N3.frac (4992930390569494806837780991375598406515041) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6361492904374373588708212064822170506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((862971177306 : Int)-1) * 6361492904374373588708212064822170506250000 < (4992930390569494806837780991375598406515041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1967714396763653301981764109414132681128815 rfl
  have hInt18 : (4992930390569494806837780991375598406515041 : Int) * 1099511627776 ≤ (862971177306 : Int) * 6361492904374373588708212064822170506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4393778507610720286726447955408037825121184 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK)) = N3.frac (862971177306) 1099511627776 := root129_rup_cert (862971177306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P03LogUp = N3.frac (431485588653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862971177306 : Int) * 549755813888 = (431485588653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P03LogArgument / pow2z q11EdgeS003G002082P03LogK)) = q11EdgeS003G002082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P03LogY_exact : logCoordinate q11EdgeS003G002082P03LogDown = q11EdgeS003G002082P03LogY := by
  have hBridge1 : q11EdgeS003G002082P03LogDown = N3.frac (862971177305) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((862971177305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-236540450471 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P03LogDown - (1 : Rat)) = N3.frac (-236540450471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((862971177305 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1962482805081 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P03LogDown + (1 : Rat)) = N3.frac (1962482805081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-236540450471 : Int) * 1099511627776 * (1962482805081 : Int) = (-236540450471 : Int) * 1099511627776 * (1962482805081 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P03LogDown - (1 : Rat)) / (q11EdgeS003G002082P03LogDown + (1 : Rat))) = N3.frac (-236540450471) (1962482805081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P03LogDown = ((q11EdgeS003G002082P03LogDown - (1 : Rat)) / (q11EdgeS003G002082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P03LogDown = N3.frac (-236540450471) (1962482805081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt23 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-236540450471 : Int) * 1962482805081 = (-236540450471 : Int) * 1962482805081 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P03LogDown = q11EdgeS003G002082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P03LogH0 : Rat := ((327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532 : Rat) / 326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385)
def q11EdgeS003G002082P03LogH1 : Rat := ((28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867 : Rat) / 84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785)
def q11EdgeS003G002082P03LogH2 : Rat := ((4444882921110401298670220424435535277570917173114626500394493209680079376992 : Rat) / 21993578154290481611992909607537130101187773126235015770230574156194046095185)
def q11EdgeS003G002082P03LogH3 : Rat := ((165026443911617114184379958606527264826240791569751 : Rat) / 1142126388950941338075076147722025036166765442137517)
def q11EdgeS003G002082P03LogH4 : Rat := ((4763143202778411674519860 : Rat) / 42364726362624492633582171)
def q11EdgeS003G002082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P03LogP1 : Rat := ((55951384709023604121841 : Rat) / 3851338760238590239416561)
def q11EdgeS003G002082P03LogP2 : Rat := ((3130557450857160381284688357813105884773229281 : Rat) / 14832810246116121273702287632753571898269681066721)
def q11EdgeS003G002082P03LogP3 : Rat := ((175159024286609236360073004742701655081204311481105285639603752826321 : Rat) / 57126177024131121070111453526070467795292917211000040961637854951153366481)
def q11EdgeS003G002082P03LogP4 : Rat := ((9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961 : Rat) / 220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841)
def q11EdgeS003G002082P03LogP5 : Rat := ((548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201 : Rat) / 847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801)
def q11EdgeS003G002082P03LogP6 : Rat := ((30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041 : Rat) / 3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361)
theorem q11EdgeS003G002082P03LogH6_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 6 0 = q11EdgeS003G002082P03LogH6 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P03LogH5_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 5 1 = q11EdgeS003G002082P03LogH5 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55951384709023604121841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3851338760238590239416561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH6)) = q11EdgeS003G002082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 5 0 q11EdgeS003G002082P03LogH6 q11EdgeS003G002082P03LogH5 q11EdgeS003G002082P03LogH6_exact hBridge32
theorem q11EdgeS003G002082P03LogH4_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 4 2 = q11EdgeS003G002082P03LogH4 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH4 = N3.frac (4763143202778411674519860) (42364726362624492633582171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42364726362624492633582171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55951384709023604121841 : Int) * (1 : Int) * (42364726362624492633582171 : Int) = (55951384709023604121841 : Int) * 3851338760238590239416561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH5) = N3.frac (55951384709023604121841) (42364726362624492633582171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42364726362624492633582171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42364726362624492633582171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42364726362624492633582171 + (55951384709023604121841 : Int) * 9) * (42364726362624492633582171 : Int) = (4763143202778411674519860 : Int) * 9 * 42364726362624492633582171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH5)) = N3.frac (4763143202778411674519860) (42364726362624492633582171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42364726362624492633582171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42364726362624492633582171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4763143202778411674519860 : Int) * 42364726362624492633582171 = (4763143202778411674519860 : Int) * 42364726362624492633582171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH5)) = q11EdgeS003G002082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 4 1 q11EdgeS003G002082P03LogH5 q11EdgeS003G002082P03LogH4 q11EdgeS003G002082P03LogH5_exact hBridge32
theorem q11EdgeS003G002082P03LogH3_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 3 3 = q11EdgeS003G002082P03LogH3 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH3 = N3.frac (165026443911617114184379958606527264826240791569751) (1142126388950941338075076147722025036166765442137517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P03LogH4 = N3.frac (4763143202778411674519860) (42364726362624492633582171) := rfl
  have hInt19 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42364726362624492633582171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163160912707277334010725163960289290880966491733931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55951384709023604121841 : Int) * (4763143202778411674519860 : Int) * (163160912707277334010725163960289290880966491733931 : Int) = (266504457762825739093542092319710563610614262260 : Int) * 3851338760238590239416561 * 42364726362624492633582171 := rfl
  have hBridge23 : ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH4) = N3.frac (266504457762825739093542092319710563610614262260) (163160912707277334010725163960289290880966491733931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163160912707277334010725163960289290880966491733931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1142126388950941338075076147722025036166765442137517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163160912707277334010725163960289290880966491733931 + (266504457762825739093542092319710563610614262260 : Int) * 7) * (1142126388950941338075076147722025036166765442137517 : Int) = (165026443911617114184379958606527264826240791569751 : Int) * 7 * 163160912707277334010725163960289290880966491733931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH4)) = N3.frac (165026443911617114184379958606527264826240791569751) (1142126388950941338075076147722025036166765442137517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142126388950941338075076147722025036166765442137517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1142126388950941338075076147722025036166765442137517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165026443911617114184379958606527264826240791569751 : Int) * 1142126388950941338075076147722025036166765442137517 = (165026443911617114184379958606527264826240791569751 : Int) * 1142126388950941338075076147722025036166765442137517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH4)) = q11EdgeS003G002082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 3 2 q11EdgeS003G002082P03LogH4 q11EdgeS003G002082P03LogH3 q11EdgeS003G002082P03LogH4_exact hBridge32
theorem q11EdgeS003G002082P03LogH2_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 2 4 = q11EdgeS003G002082P03LogH2 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH2 = N3.frac (4444882921110401298670220424435535277570917173114626500394493209680079376992) (21993578154290481611992909607537130101187773126235015770230574156194046095185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P03LogH3 = N3.frac (165026443911617114184379958606527264826240791569751) (1142126388950941338075076147722025036166765442137517) := rfl
  have hInt19 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1142126388950941338075076147722025036166765442137517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4398715630858096322398581921507426020237554625247003154046114831238809219037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55951384709023604121841 : Int) * (165026443911617114184379958606527264826240791569751 : Int) * (4398715630858096322398581921507426020237554625247003154046114831238809219037 : Int) = (9233458050460995254327700585621851466672509573524669269675675688254031591 : Int) * 3851338760238590239416561 * 1142126388950941338075076147722025036166765442137517 := rfl
  have hBridge23 : ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH3) = N3.frac (9233458050460995254327700585621851466672509573524669269675675688254031591) (4398715630858096322398581921507426020237554625247003154046114831238809219037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4398715630858096322398581921507426020237554625247003154046114831238809219037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21993578154290481611992909607537130101187773126235015770230574156194046095185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4398715630858096322398581921507426020237554625247003154046114831238809219037 + (9233458050460995254327700585621851466672509573524669269675675688254031591 : Int) * 5) * (21993578154290481611992909607537130101187773126235015770230574156194046095185 : Int) = (4444882921110401298670220424435535277570917173114626500394493209680079376992 : Int) * 5 * 4398715630858096322398581921507426020237554625247003154046114831238809219037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH3)) = N3.frac (4444882921110401298670220424435535277570917173114626500394493209680079376992) (21993578154290481611992909607537130101187773126235015770230574156194046095185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21993578154290481611992909607537130101187773126235015770230574156194046095185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21993578154290481611992909607537130101187773126235015770230574156194046095185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4444882921110401298670220424435535277570917173114626500394493209680079376992 : Int) * 21993578154290481611992909607537130101187773126235015770230574156194046095185 = (4444882921110401298670220424435535277570917173114626500394493209680079376992 : Int) * 21993578154290481611992909607537130101187773126235015770230574156194046095185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH3)) = q11EdgeS003G002082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 2 3 q11EdgeS003G002082P03LogH3 q11EdgeS003G002082P03LogH2 q11EdgeS003G002082P03LogH3_exact hBridge32
theorem q11EdgeS003G002082P03LogH1_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 1 5 = q11EdgeS003G002082P03LogH1 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH1 = N3.frac (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867) (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P03LogH2 = N3.frac (4444882921110401298670220424435535277570917173114626500394493209680079376992) (21993578154290481611992909607537130101187773126235015770230574156194046095185) := rfl
  have hInt19 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21993578154290481611992909607537130101187773126235015770230574156194046095185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55951384709023604121841 : Int) * (4444882921110401298670220424435535277570917173114626500394493209680079376992 : Int) * (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) = (248697354305616678081309582992688114999888188891253056761890946773272843088023170969573070540082272 : Int) * 3851338760238590239416561 * 21993578154290481611992909607537130101187773126235015770230574156194046095185 := rfl
  have hBridge23 : ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH2) = N3.frac (248697354305616678081309582992688114999888188891253056761890946773272843088023170969573070540082272) (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 + (248697354305616678081309582992688114999888188891253056761890946773272843088023170969573070540082272 : Int) * 3) * (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) = (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867 : Int) * 3 * 84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH2)) = N3.frac (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867) (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867 : Int) * 84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 = (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867 : Int) * 84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH2)) = q11EdgeS003G002082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 1 4 q11EdgeS003G002082P03LogH2 q11EdgeS003G002082P03LogH1 q11EdgeS003G002082P03LogH2_exact hBridge32
theorem q11EdgeS003G002082P03LogH0_exact : hsum (q11EdgeS003G002082P03LogY ^ 2) 0 6 = q11EdgeS003G002082P03LogH0 := by
  have hBridge1 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt2 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge6 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge8 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P03LogH0 = N3.frac (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532) (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P03LogH1 = N3.frac (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867) (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785) := rfl
  have hInt19 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55951384709023604121841 : Int) * (28483604028290831747679504719474030841069305245690269233844335589716636171391096124271424382097201867 : Int) * (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) = (1593697086886394777311961361797428081722016534282376009748355597155879650140975443013163521129502999471419692194973840677147 : Int) * 3851338760238590239416561 * 84704720021955645208794585409444028178208251170397048531247333928830089984909218859905553934671358785 := rfl
  have hBridge23 : ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH1) = N3.frac (1593697086886394777311961361797428081722016534282376009748355597155879650140975443013163521129502999471419692194973840677147) (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 + (1593697086886394777311961361797428081722016534282376009748355597155879650140975443013163521129502999471419692194973840677147 : Int) * 1) * (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) = (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532 : Int) * 1 * 326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH1)) = N3.frac (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532) (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532 : Int) * 326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 = (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532 : Int) * 326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P03LogY ^ 2) * q11EdgeS003G002082P03LogH1)) = q11EdgeS003G002082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 0 5 q11EdgeS003G002082P03LogH1 q11EdgeS003G002082P03LogH0 q11EdgeS003G002082P03LogH1_exact hBridge32
theorem q11EdgeS003G002082P03LogP0_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P03LogP0 := by
  have hBridge1 : q11EdgeS003G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P03LogP1_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P03LogP1 := by
  have hBridge1 : q11EdgeS003G002082P03LogP1 = N3.frac (55951384709023604121841) (3851338760238590239416561) := rfl
  have hBridge2 : q11EdgeS003G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt4 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge8 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge10 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55951384709023604121841 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1 * 3851338760238590239416561 := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogP0 * (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55951384709023604121841 : Int) * 3851338760238590239416561 = (55951384709023604121841 : Int) * 3851338760238590239416561 := rfl
  have hBridge19 : (q11EdgeS003G002082P03LogP0 * (q11EdgeS003G002082P03LogY ^ 2)) = q11EdgeS003G002082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 0 q11EdgeS003G002082P03LogP0 q11EdgeS003G002082P03LogP1 q11EdgeS003G002082P03LogP0_exact hBridge19
theorem q11EdgeS003G002082P03LogP2_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P03LogP2 := by
  have hBridge1 : q11EdgeS003G002082P03LogP2 = N3.frac (3130557450857160381284688357813105884773229281) (14832810246116121273702287632753571898269681066721) := rfl
  have hBridge2 : q11EdgeS003G002082P03LogP1 = N3.frac (55951384709023604121841) (3851338760238590239416561) := rfl
  have hBridge3 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt4 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge8 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge10 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge9.trans hBridge8
  have hInt11 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14832810246116121273702287632753571898269681066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55951384709023604121841 : Int) * (55951384709023604121841 : Int) * (14832810246116121273702287632753571898269681066721 : Int) = (3130557450857160381284688357813105884773229281 : Int) * 3851338760238590239416561 * 3851338760238590239416561 := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogP1 * (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (3130557450857160381284688357813105884773229281) (14832810246116121273702287632753571898269681066721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14832810246116121273702287632753571898269681066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14832810246116121273702287632753571898269681066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3130557450857160381284688357813105884773229281 : Int) * 14832810246116121273702287632753571898269681066721 = (3130557450857160381284688357813105884773229281 : Int) * 14832810246116121273702287632753571898269681066721 := rfl
  have hBridge19 : (q11EdgeS003G002082P03LogP1 * (q11EdgeS003G002082P03LogY ^ 2)) = q11EdgeS003G002082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 1 q11EdgeS003G002082P03LogP1 q11EdgeS003G002082P03LogP2 q11EdgeS003G002082P03LogP1_exact hBridge19
theorem q11EdgeS003G002082P03LogP3_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P03LogP3 := by
  have hBridge1 : q11EdgeS003G002082P03LogP3 = N3.frac (175159024286609236360073004742701655081204311481105285639603752826321) (57126177024131121070111453526070467795292917211000040961637854951153366481) := rfl
  have hBridge2 : q11EdgeS003G002082P03LogP2 = N3.frac (3130557450857160381284688357813105884773229281) (14832810246116121273702287632753571898269681066721) := rfl
  have hBridge3 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt4 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge8 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge10 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge9.trans hBridge8
  have hInt11 : (14832810246116121273702287632753571898269681066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57126177024131121070111453526070467795292917211000040961637854951153366481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3130557450857160381284688357813105884773229281 : Int) * (55951384709023604121841 : Int) * (57126177024131121070111453526070467795292917211000040961637854951153366481 : Int) = (175159024286609236360073004742701655081204311481105285639603752826321 : Int) * 14832810246116121273702287632753571898269681066721 * 3851338760238590239416561 := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogP2 * (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (175159024286609236360073004742701655081204311481105285639603752826321) (57126177024131121070111453526070467795292917211000040961637854951153366481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57126177024131121070111453526070467795292917211000040961637854951153366481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57126177024131121070111453526070467795292917211000040961637854951153366481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175159024286609236360073004742701655081204311481105285639603752826321 : Int) * 57126177024131121070111453526070467795292917211000040961637854951153366481 = (175159024286609236360073004742701655081204311481105285639603752826321 : Int) * 57126177024131121070111453526070467795292917211000040961637854951153366481 := rfl
  have hBridge19 : (q11EdgeS003G002082P03LogP2 * (q11EdgeS003G002082P03LogY ^ 2)) = q11EdgeS003G002082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 2 q11EdgeS003G002082P03LogP2 q11EdgeS003G002082P03LogP3 q11EdgeS003G002082P03LogP2_exact hBridge19
theorem q11EdgeS003G002082P03LogP4_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P03LogP4 := by
  have hBridge1 : q11EdgeS003G002082P03LogP4 = N3.frac (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961) (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841) := rfl
  have hBridge2 : q11EdgeS003G002082P03LogP3 = N3.frac (175159024286609236360073004742701655081204311481105285639603752826321) (57126177024131121070111453526070467795292917211000040961637854951153366481) := rfl
  have hBridge3 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt4 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge8 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge10 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge9.trans hBridge8
  have hInt11 : (57126177024131121070111453526070467795292917211000040961637854951153366481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175159024286609236360073004742701655081204311481105285639603752826321 : Int) * (55951384709023604121841 : Int) * (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 : Int) = (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961 : Int) * 57126177024131121070111453526070467795292917211000040961637854951153366481 * 3851338760238590239416561 := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogP3 * (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961) (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961 : Int) * 220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 = (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961 : Int) * 220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 := rfl
  have hBridge19 : (q11EdgeS003G002082P03LogP3 * (q11EdgeS003G002082P03LogY ^ 2)) = q11EdgeS003G002082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 3 q11EdgeS003G002082P03LogP3 q11EdgeS003G002082P03LogP4 q11EdgeS003G002082P03LogP3_exact hBridge19
theorem q11EdgeS003G002082P03LogP5_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P03LogP5 := by
  have hBridge1 : q11EdgeS003G002082P03LogP5 = N3.frac (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201) (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801) := rfl
  have hBridge2 : q11EdgeS003G002082P03LogP4 = N3.frac (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961) (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841) := rfl
  have hBridge3 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt4 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge8 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge10 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge9.trans hBridge8
  have hInt11 : (220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9800389953117282135685967338204280994011088767430836524672017225037218646722262328995776961 : Int) * (55951384709023604121841 : Int) * (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 : Int) = (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201 : Int) * 220012259797287390152713208855698774488852600442589736444798269945013220740023945090663776453691841 * 3851338760238590239416561 := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogP4 * (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201) (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201 : Int) * 847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 = (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201 : Int) * 847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 := rfl
  have hBridge19 : (q11EdgeS003G002082P03LogP4 * (q11EdgeS003G002082P03LogY ^ 2)) = q11EdgeS003G002082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 4 q11EdgeS003G002082P03LogP4 q11EdgeS003G002082P03LogP5 q11EdgeS003G002082P03LogP4_exact hBridge19
theorem q11EdgeS003G002082P03LogP6_exact : (q11EdgeS003G002082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P03LogP6 := by
  have hBridge1 : q11EdgeS003G002082P03LogP6 = N3.frac (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041) (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361) := rfl
  have hBridge2 : q11EdgeS003G002082P03LogP5 = N3.frac (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201) (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801) := rfl
  have hBridge3 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hInt4 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge8 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge10 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge9.trans hBridge8
  have hInt11 : (847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (548345388565314856168801388757969943393816272941201802272184109783000958643248690669158031796570670095561904705201 : Int) * (55951384709023604121841 : Int) * (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 : Int) = (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041 : Int) * 847341743884975446294000117351567860602159662122780188723256096510449538484638936376871838553668194022698062159866325978801 * 3851338760238590239416561 := rfl
  have hBridge15 : (q11EdgeS003G002082P03LogP5 * (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041) (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041 : Int) * 3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 = (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041 : Int) * 3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 := rfl
  have hBridge19 : (q11EdgeS003G002082P03LogP5 * (q11EdgeS003G002082P03LogY ^ 2)) = q11EdgeS003G002082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03LogY ^ 2) 5 q11EdgeS003G002082P03LogP5 q11EdgeS003G002082P03LogP6 q11EdgeS003G002082P03LogP5_exact hBridge19
def q11EdgeS003G002082P03LogPositive : QI := ⟨((628950485201 : Rat) / 549755813888), ((1257900970409 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P03LogPositive_exact : logPos q11EdgeS003G002082P03LogArgument q11EdgeS003G002082P03LogK = q11EdgeS003G002082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P03LogArgument q11EdgeS003G002082P03LogK q11EdgeS003G002082P03LogDown q11EdgeS003G002082P03LogUp q11EdgeS003G002082P03LogY q11EdgeS003G002082P03LogH0 q11EdgeS003G002082P03LogP6 q11EdgeS003G002082P03LogPositive
    q11EdgeS003G002082P03LogDown_exact q11EdgeS003G002082P03LogUp_exact q11EdgeS003G002082P03LogY_exact q11EdgeS003G002082P03LogH0_exact q11EdgeS003G002082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03LogDown = N3.frac (862971177305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P03LogUp = N3.frac (431485588653) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P03LogY = N3.frac (-236540450471) (1962482805081) := rfl
  have hBridge7 : q11EdgeS003G002082P03LogH0 = N3.frac (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532) (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385) := rfl
  have hBridge8 : q11EdgeS003G002082P03LogP6 = N3.frac (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041) (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (862971177305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862971177304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1962482805081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962482805080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-236540450471 : Int) * 1 < (0 : Int) * 1962482805081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236540450470 rfl
  have hBridge16 : q11EdgeS003G002082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082P03LogY) = N3.frac (236540450471) (1962482805081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-236540450471) (1962482805081))
  have hInt18 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-236540450471 : Int) * (327820268482601941600502006542151054413553486451552748668201952753678951966726965948108821364291757698210173623743509342515532 : Int) * (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) = (-77542753980398826892361979347219799460309574413102882487394735217957078200720767928828738216038441159807016539395412161241020971594215572 : Int) * 1962482805081 * 326226571395715546823190045180353626331831469917270372658453597156523072316585990505095657843162254698738753931548535501838385 := rfl
  have hBridge22 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0) = N3.frac (-77542753980398826892361979347219799460309574413102882487394735217957078200720767928828738216038441159807016539395412161241020971594215572) (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77542753980398826892361979347219799460309574413102882487394735217957078200720767928828738216038441159807016539395412161241020971594215572 : Int) * (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) = (-155085507960797653784723958694439598920619148826205764974789470435914156401441535857657476432076882319614033078790824322482041943188431144 : Int) * 1 * 640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) = N3.frac (-155085507960797653784723958694439598920619148826205764974789470435914156401441535857657476432076882319614033078790824322482041943188431144) (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6404366585082111001944527926533194069806047385605116462366639129957398025260690015342522841068574563346530626190638090676229244201800111066849670398371347797241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236540450471 : Int) * (30680683789036964302576254525862179771129540509201412488087596094915178569936708251889034722313798515426115929908401042483528595590395041 : Int) * (6404366585082111001944527926533194069806047385605116462366639129957398025260690015342522841068574563346530626190638090676229244201800111066849670398371347797241 : Int) = (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * 1962482805081 * 3263400101392366387501543611815528257455988052211841637072320721482469267709385104476399551233767981827792585251510976306799720021470116139494323361 := rfl
  have hBridge32 : ((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) = N3.frac (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311) (6404366585082111001944527926533194069806047385605116462366639129957398025260690015342522841068574563346530626190638090676229244201800111066849670398371347797241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1962482805081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-236540450471 : Int) * (-236540450471 : Int) * (3851338760238590239416561 : Int) = (55951384709023604121841 : Int) * 1962482805081 * 1962482805081 := rfl
  have hBridge37 : (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) = N3.frac (55951384709023604121841) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082P03LogY ^ 2) = (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogY) := pow_two q11EdgeS003G002082P03LogY
  have hBridge39 : (q11EdgeS003G002082P03LogY ^ 2) = N3.frac (55951384709023604121841) (3851338760238590239416561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3851338760238590239416561 - (55951384709023604121841 : Int) * 1) * (3851338760238590239416561 : Int) = (3795387375529566635294720 : Int) * 1 * 3851338760238590239416561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2)) = N3.frac (3795387375529566635294720) (3851338760238590239416561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6404366585082111001944527926533194069806047385605116462366639129957398025260690015342522841068574563346530626190638090676229244201800111066849670398371347797241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3851338760238590239416561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6311325385403964221533548099419396497994073394442199136283009613361522149592342504653379457053324480537690725654813764762943844591242635938194582499433455288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3795387375529566635294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * 3851338760238590239416561 * (6311325385403964221533548099419396497994073394442199136283009613361522149592342504653379457053324480537690725654813764762943844591242635938194582499433455288320 : Int) = (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * 6404366585082111001944527926533194069806047385605116462366639129957398025260690015342522841068574563346530626190638090676229244201800111066849670398371347797241 * (3795387375529566635294720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))) = N3.frac (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311) (6311325385403964221533548099419396497994073394442199136283009613361522149592342504653379457053324480537690725654813764762943844591242635938194582499433455288320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6311325385403964221533548099419396497994073394442199136283009613361522149592342504653379457053324480537690725654813764762943844591242635938194582499433455288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * (3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 : Int) = (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * 1 * 6311325385403964221533548099419396497994073394442199136283009613361522149592342504653379457053324480537690725654813764762943844591242635938194582499433455288320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2)))) = N3.frac (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311) (3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G002082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G002082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((431485588653 : Int) * 1099511627776 - (862971177305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G002082P03LogUp - q11EdgeS003G002082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (862971177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (862971177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (862971177305 : Int) = (1 : Int) * 1099511627776 * (862971177305 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082P03LogUp - q11EdgeS003G002082P03LogDown) / q11EdgeS003G002082P03LogDown) = N3.frac (1) (862971177305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (48597205467610524505808320365529353034554365137204933349379174022883720551861037285831021819310598500140218587542065988674667603352568296724098285245637605720064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155085507960797653784723958694439598920619148826205764974789470435914156401441535857657476432076882319614033078790824322482041943188431144 : Int) * 3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 - (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * 640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185) * (48597205467610524505808320365529353034554365137204933349379174022883720551861037285831021819310598500140218587542065988674667603352568296724098285245637605720064 : Int) = (-11772191580951791645327631644793488740837356271965856121802663104243462934191733200416824943890435370431178343070889010429344698357329056966007316285939858855583 : Int) * 640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 * 3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) = N3.frac (-11772191580951791645327631644793488740837356271965856121802663104243462934191733200416824943890435370431178343070889010429344698357329056966007316285939858855583) (48597205467610524505808320365529353034554365137204933349379174022883720551861037285831021819310598500140218587542065988674667603352568296724098285245637605720064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48597205467610524505808320365529353034554365137204933349379174022883720551861037285831021819310598500140218587542065988674667603352568296724098285245637605720064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23172953351788770916847381766094852940823729103662935900392138492051944995813864367404471311240481615133389753123314852082570840526851795541810171721285632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11772191580951791645327631644793488740837356271965856121802663104243462934191733200416824943890435370431178343070889010429344698357329056966007316285939858855583 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 48597205467610524505808320365529353034554365137204933349379174022883720551861037285831021819310598500140218587542065988674667603352568296724098285245637605720064) * (23172953351788770916847381766094852940823729103662935900392138492051944995813864367404471311240481615133389753123314852082570840526851795541810171721285632000000000000000000000 : Int) = (26511116182795236424656690955693241933323401204576832248467456565309866585191887559284405495481127349719986238280670624824850348524470807130420673149756685343943029407398496213 : Int) * 48597205467610524505808320365529353034554365137204933349379174022883720551861037285831021819310598500140218587542065988674667603352568296724098285245637605720064 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogK : Rat) * L2.lo)) = N3.frac (26511116182795236424656690955693241933323401204576832248467456565309866585191887559284405495481127349719986238280670624824850348524470807130420673149756685343943029407398496213) (23172953351788770916847381766094852940823729103662935900392138492051944995813864367404471311240481615133389753123314852082570840526851795541810171721285632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155085507960797653784723958694439598920619148826205764974789470435914156401441535857657476432076882319614033078790824322482041943188431144 : Int) * 3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 + (7257222764217110667401733591375392522724965192541744830401724901598736811468234547860735209921466296258024504578402244356379862598562027198984514311 : Int) * 640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185) * (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 : Int) = (-19620319301213781973649574393729192243704990303776545323120628939111816345370820177706005533027207876609328635243569759480549848718587595329952676413685226358007 : Int) * 640214036924620963594735798206295509155223127603396227941456222495408164376749891527786958628282059956601402408387987013745307827118834185 * 3155662692701982110766774049709698248997036697221099568141504806680761074796171252326689728526662240268845362827406882381471922295621317969097291249716727644160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) = N3.frac (-19620319301213781973649574393729192243704990303776545323120628939111816345370820177706005533027207876609328635243569759480549848718587595329952676413685226358007) (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862971177305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19620319301213781973649574393729192243704990303776545323120628939111816345370820177706005533027207876609328635243569759480549848718587595329952676413685226358007 : Int) * 862971177305 + (1 : Int) * 80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440) * (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 : Int) = (-19620319301119925603267703171770010697855595285600260244229470013201175163393784143106085473058921413887151731796457594696703037742901321637248993350893655114999 : Int) * 80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 * 862971177305 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogUp - q11EdgeS003G002082P03LogDown) / q11EdgeS003G002082P03LogDown)) = N3.frac (-19620319301119925603267703171770010697855595285600260244229470013201175163393784143106085473058921413887151731796457594696703037742901321637248993350893655114999) (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7724317783929590305615793922031617646941243034554311966797379497350648331937954789134823770413493871711129917707771617360856946842283931847270057240428544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19620319301119925603267703171770010697855595285600260244229470013201175163393784143106085473058921413887151731796457594696703037742901321637248993350893655114999 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440) * (7724317783929590305615793922031617646941243034554311966797379497350648331937954789134823770413493871711129917707771617360856946842283931847270057240428544000000000000000000000 : Int) = (8837038727642890920941962067887099119518383856505945775488553571295719946499277502906696105769164050482196478400933045197214741865072790475874460700268321762474792572383220409 : Int) * 80995342446017540843013867275882255057590608562008222248965290038139534253101728809718369698850997500233697645903443314457779338920947161206830475409396009533440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogUp - q11EdgeS003G002082P03LogDown) / q11EdgeS003G002082P03LogDown)) + ((q11EdgeS003G002082P03LogK : Rat) * L2.hi)) = N3.frac (8837038727642890920941962067887099119518383856505945775488553571295719946499277502906696105769164050482196478400933045197214741865072790475874460700268321762474792572383220409) (7724317783929590305615793922031617646941243034554311966797379497350648331937954789134823770413493871711129917707771617360856946842283931847270057240428544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23172953351788770916847381766094852940823729103662935900392138492051944995813864367404471311240481615133389753123314852082570840526851795541810171721285632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1257900970402 : Int) * 23172953351788770916847381766094852940823729103662935900392138492051944995813864367404471311240481615133389753123314852082570840526851795541810171721285632000000000000000000000 ≤ (26511116182795236424656690955693241933323401204576832248467456565309866585191887559284405495481127349719986238280670624824850348524470807130420673149756685343943029407398496213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8472548143847880560377436391341795151015284946548628002310888491935052095066067625722950516043627526798199452433250672106154366882269490651174949037178621937357228650201612288 rfl
  have hInt115 : (26511116182795236424656690955693241933323401204576832248467456565309866585191887559284405495481127349719986238280670624824850348524470807130420673149756685343943029407398496213 : Int) * 1099511627776 < ((1257900970402 : Int)+1) * 23172953351788770916847381766094852940823729103662935900392138492051944995813864367404471311240481615133389753123314852082570840526851795541810171721285632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14700405207940890356469945374753057789808444157114307898081250000116892900747796741681520795196854088335190300690064179976416473644582304890635222684107010062642771349798387711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogK : Rat) * L2.lo))) = N3.frac (1257900970402) 1099511627776 := root129_rdn_cert (1257900970402 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7724317783929590305615793922031617646941243034554311966797379497350648331937954789134823770413493871711129917707771617360856946842283931847270057240428544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1257900970409 : Int)-1) * 7724317783929590305615793922031617646941243034554311966797379497350648331937954789134823770413493871711129917707771617360856946842283931847270057240428544000000000000000000000 < (8837038727642890920941962067887099119518383856505945775488553571295719946499277502906696105769164050482196478400933045197214741865072790475874460700268321762474792572383220409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5383211139331973950871240946907461100013148614619433202311306044552411529352171155214489009269904735697617640516546422112808819108576893201391233643858463429028975568574480383 rfl
  have hInt119 : (8837038727642890920941962067887099119518383856505945775488553571295719946499277502906696105769164050482196478400933045197214741865072790475874460700268321762474792572383220409 : Int) * 1099511627776 ≤ (1257900970409 : Int) * 7724317783929590305615793922031617646941243034554311966797379497350648331937954789134823770413493871711129917707771617360856946842283931847270057240428544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2341106644597616354744552975124156546928094419934878764486073452798236802585783633920334761143589136013512277191225195248048127733707038645878823596570080570971024431425519616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogUp - q11EdgeS003G002082P03LogDown) / q11EdgeS003G002082P03LogDown)) + ((q11EdgeS003G002082P03LogK : Rat) * L2.hi))) = N3.frac (1257900970409) 1099511627776 := root129_rup_cert (1257900970409 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082P03LogPositive.lo = N3.frac (628950485201) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G002082P03LogPositive.hi = N3.frac (1257900970409) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1257900970402 : Int) * 549755813888 = (628950485201 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogK : Rat) * L2.lo))) = q11EdgeS003G002082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1257900970409 : Int) * 1099511627776 = (1257900970409 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082P03LogY * q11EdgeS003G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P03LogY) * q11EdgeS003G002082P03LogP6) / ((1 : Rat) - (q11EdgeS003G002082P03LogY ^ 2))))) + ((q11EdgeS003G002082P03LogUp - q11EdgeS003G002082P03LogDown) / q11EdgeS003G002082P03LogDown)) + ((q11EdgeS003G002082P03LogK : Rat) * L2.hi))) = q11EdgeS003G002082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082P03LogValue : QI := ⟨((628950485201 : Rat) / 549755813888), ((1257900970409 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P03LogValue_exact : logI q11EdgeS003G002082P03LogArgument = q11EdgeS003G002082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P03LogArgument q11EdgeS003G002082P03LogK q11EdgeS003G002082P03LogPositive q11EdgeS003G002082P03LogValue q11EdgeS003G002082P03LogK_exact q11EdgeS003G002082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03LogArgument = N3.frac (4992930390569494806837780991375598406515041) (1590373226093593397177053016205542626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1590373226093593397177053016205542626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590373226093593397177053016205542626562499 rfl
  have hInt7 : (0 : Int) * 1590373226093593397177053016205542626562500 < (4992930390569494806837780991375598406515041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4992930390569494806837780991375598406515040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P03LogPositive.lo = N3.frac (628950485201) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G002082P03LogPositive.hi = N3.frac (1257900970409) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082P03LogValue.lo = N3.frac (628950485201) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G002082P03LogValue.hi = N3.frac (1257900970409) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (628950485201 : Int) * 549755813888 = (628950485201 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G002082P03LogPositive.lo = q11EdgeS003G002082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257900970409 : Int) * 1099511627776 = (1257900970409 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082P03LogPositive.hi = q11EdgeS003G002082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P03AtanMagnitude : Rat := ((2218145275053622405071 : Rat) / 269744192387500000000)
def q11EdgeS003G002082P03AtanReduced : Rat := ((269744192387500000000 : Rat) / 2218145275053622405071)
def q11EdgeS003G002082P03AtanRatio : Rat := ((269744192387500000000 : Rat) / 2218145275053622405071)
def q11EdgeS003G002082P03AtanDown : Rat := ((66854700499 : Rat) / 549755813888)
def q11EdgeS003G002082P03AtanUp : Rat := ((133709400999 : Rat) / 1099511627776)
def q11EdgeS003G002082P03AtanIndex : Nat := 0
theorem q11EdgeS003G002082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P03AtanArgument = q11EdgeS003G002082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P03AtanArgument = N3.frac (2218145275053622405071) (269744192387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (269744192387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269744192387499999999 rfl
  have hInt5 : (0 : Int) * 269744192387500000000 ≤ (2218145275053622405071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218145275053622405071 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P03AtanMagnitude = N3.frac (2218145275053622405071) (269744192387500000000) := rfl
  have hInt8 : (269744192387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (269744192387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218145275053622405071 : Int) * 269744192387500000000 = (2218145275053622405071 : Int) * 269744192387500000000 := rfl
  have hBridge11 : q11EdgeS003G002082P03AtanArgument = q11EdgeS003G002082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P03AtanMagnitude = q11EdgeS003G002082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P03AtanMagnitude = N3.frac (2218145275053622405071) (269744192387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (269744192387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269744192387499999999 rfl
  have hInt5 : (1 : Int) * 269744192387500000000 < (2218145275053622405071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948401082666122405070 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (269744192387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 269744192387500000000 * (2218145275053622405071 : Int) = (269744192387500000000 : Int) * 1 * (2218145275053622405071 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P03AtanMagnitude) = N3.frac (269744192387500000000) (2218145275053622405071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P03AtanReduced = N3.frac (269744192387500000000) (2218145275053622405071) := rfl
  have hInt14 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (269744192387500000000 : Int) * 2218145275053622405071 = (269744192387500000000 : Int) * 2218145275053622405071 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P03AtanMagnitude) = q11EdgeS003G002082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P03AtanIndex_exact : atIdx q11EdgeS003G002082P03AtanReduced = q11EdgeS003G002082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P03AtanReduced = N3.frac (269744192387500000000) (2218145275053622405071) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2218145275053622405071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218145275053622405070 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (269744192387500000000 : Int) * 8 < (1 : Int) * 2218145275053622405071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60191735953622405070 rfl
  have hBridge13 : q11EdgeS003G002082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082P03AtanIndex]
theorem q11EdgeS003G002082P03AtanRatio_exact : (q11EdgeS003G002082P03AtanReduced - (q11EdgeS003G002082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P03AtanReduced * ((q11EdgeS003G002082P03AtanIndex : Rat) / 4)) = q11EdgeS003G002082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P03AtanReduced = N3.frac (269744192387500000000) (2218145275053622405071) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((269744192387500000000 : Int) * 1 - (0 : Int) * 2218145275053622405071) * (2218145275053622405071 : Int) = (269744192387500000000 : Int) * 2218145275053622405071 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082P03AtanReduced - ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (269744192387500000000) (2218145275053622405071) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269744192387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2218145275053622405071 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082P03AtanReduced * ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P03AtanReduced * ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (269744192387500000000 : Int) * 1 * (2218145275053622405071 : Int) = (269744192387500000000 : Int) * 2218145275053622405071 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P03AtanReduced - ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P03AtanReduced * ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (269744192387500000000) (2218145275053622405071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P03AtanRatio = N3.frac (269744192387500000000) (2218145275053622405071) := rfl
  have hInt35 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2218145275053622405071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (269744192387500000000 : Int) * 2218145275053622405071 = (269744192387500000000 : Int) * 2218145275053622405071 := rfl
  have hBridge38 : ((q11EdgeS003G002082P03AtanReduced - ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P03AtanReduced * ((q11EdgeS003G002082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P03AtanDown_exact : rdn q11EdgeS003G002082P03AtanRatio = q11EdgeS003G002082P03AtanDown := by
  have hBridge1 : q11EdgeS003G002082P03AtanRatio = N3.frac (269744192387500000000) (2218145275053622405071) := rfl
  have hInt2 : 0 < (2218145275053622405071 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133709400998 : Int) * 2218145275053622405071 ≤ (269744192387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1138828643084472339142 rfl
  have hInt4 : (269744192387500000000 : Int) * 1099511627776 < ((133709400998 : Int)+1) * 2218145275053622405071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079316631969150065928 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P03AtanRatio) = N3.frac (133709400998) 1099511627776 := root129_rdn_cert (133709400998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133709400998 : Int) * 549755813888 = (66854700499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P03AtanRatio) = q11EdgeS003G002082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P03AtanUp_exact : rup q11EdgeS003G002082P03AtanRatio = q11EdgeS003G002082P03AtanUp := by
  have hBridge1 : q11EdgeS003G002082P03AtanRatio = N3.frac (269744192387500000000) (2218145275053622405071) := rfl
  have hInt2 : 0 < (2218145275053622405071 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133709400999 : Int)-1) * 2218145275053622405071 < (269744192387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1138828643084472339141 rfl
  have hInt4 : (269744192387500000000 : Int) * 1099511627776 ≤ (133709400999 : Int) * 2218145275053622405071 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1079316631969150065929 rfl
  have hBridge5 : (rup q11EdgeS003G002082P03AtanRatio) = N3.frac (133709400999) 1099511627776 := root129_rup_cert (133709400999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P03AtanUp = N3.frac (133709400999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133709400999 : Int) * 1099511627776 = (133709400999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P03AtanRatio) = q11EdgeS003G002082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P03AtanH0 : Rat := ((8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G002082P03AtanH1 : Rat := ((9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G002082P03AtanH2 : Rat := ((18931845568068417223926260785178551435839263020536480272512729087652204317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G002082P03AtanH3 : Rat := ((8940285329877857224562494793966756386618948577839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G002082P03AtanH4 : Rat := ((3284320045130931312800975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G002082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P03AtanP1 : Rat := ((4469550978810990849001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G002082P03AtanP2 : Rat := ((19976885952190286369260645903119362782698001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G002082P03AtanP3 : Rat := ((89287710161207627382591939671310850185773056265577351704375547001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G002082P03AtanP4 : Rat := ((399075972346817604497916372439269501591809204592603489517272811967773216206884769396001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G002082P03AtanP5 : Rat := ((1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G002082P03AtanP6 : Rat := ((7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G002082P03AtanH6_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 6 0 = q11EdgeS003G002082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P03AtanH5_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 5 1 = q11EdgeS003G002082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4469550978810990849001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH6)) = q11EdgeS003G002082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P03AtanDown ^ 2) 5 0 q11EdgeS003G002082P03AtanH6 q11EdgeS003G002082P03AtanH5 q11EdgeS003G002082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff728fd061b3ff2e : q11EdgeS003G002082P03AtanH4 = N3.frac (3284320045130931312800975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanH4_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 4 2 = q11EdgeS003G002082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH4 = N3.frac (3284320045130931312800975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ff728fd061b3ff2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4469550978810990849001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4469550978810990849001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH5) = N3.frac (-4469550978810990849001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4469550978810990849001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3284320045130931312800975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH5)) = N3.frac (3284320045130931312800975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3284320045130931312800975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3284320045130931312800975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH5)) = q11EdgeS003G002082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P03AtanDown ^ 2) 4 1 q11EdgeS003G002082P03AtanH5 q11EdgeS003G002082P03AtanH4 q11EdgeS003G002082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_84b4d58f635b3ed8 : q11EdgeS003G002082P03AtanH3 = N3.frac (8940285329877857224562494793966756386618948577839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanH3_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 3 3 = q11EdgeS003G002082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH3 = N3.frac (8940285329877857224562494793966756386618948577839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b4d58f635b3ed8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P03AtanH4 = N3.frac (3284320045130931312800975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ff728fd061b3ff2e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4469550978810990849001 : Int) * (3284320045130931312800975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14679435872443511688972158352177828214590575975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH4) = N3.frac (-14679435872443511688972158352177828214590575975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14679435872443511688972158352177828214590575975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8940285329877857224562494793966756386618948577839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH4)) = N3.frac (8940285329877857224562494793966756386618948577839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8940285329877857224562494793966756386618948577839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8940285329877857224562494793966756386618948577839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH4)) = q11EdgeS003G002082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P03AtanDown ^ 2) 3 2 q11EdgeS003G002082P03AtanH4 q11EdgeS003G002082P03AtanH3 q11EdgeS003G002082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82bf217067dc605e : q11EdgeS003G002082P03AtanH2 = N3.frac (18931845568068417223926260785178551435839263020536480272512729087652204317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanH2_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 2 4 = q11EdgeS003G002082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH2 = N3.frac (18931845568068417223926260785178551435839263020536480272512729087652204317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_82bf217067dc605e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P03AtanH3 = N3.frac (8940285329877857224562494793966756386618948577839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84b4d58f635b3ed8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4469550978810990849001 : Int) * (8940285329877857224562494793966756386618948577839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-39959061047005118968576493010672623671042210063966251679557612143888839 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH3) = N3.frac (-39959061047005118968576493010672623671042210063966251679557612143888839) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-39959061047005118968576493010672623671042210063966251679557612143888839 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18931845568068417223926260785178551435839263020536480272512729087652204317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH3)) = N3.frac (18931845568068417223926260785178551435839263020536480272512729087652204317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18931845568068417223926260785178551435839263020536480272512729087652204317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18931845568068417223926260785178551435839263020536480272512729087652204317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH3)) = q11EdgeS003G002082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P03AtanDown ^ 2) 2 3 q11EdgeS003G002082P03AtanH3 q11EdgeS003G002082P03AtanH2 q11EdgeS003G002082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9930829a05deb327 : q11EdgeS003G002082P03AtanH1 = N3.frac (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanH1_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 1 5 = q11EdgeS003G002082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH1 = N3.frac (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9930829a05deb327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P03AtanH2 = N3.frac (18931845568068417223926260785178551435839263020536480272512729087652204317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_82bf217067dc605e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4469550978810990849001 : Int) * (18931845568068417223926260785178551435839263020536480272512729087652204317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-84616848889458713284515288712364092239469968590564690982681998645862343535277741350852947337317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH2) = N3.frac (-84616848889458713284515288712364092239469968590564690982681998645862343535277741350852947337317) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-84616848889458713284515288712364092239469968590564690982681998645862343535277741350852947337317 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH2)) = N3.frac (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH2)) = q11EdgeS003G002082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P03AtanDown ^ 2) 1 4 q11EdgeS003G002082P03AtanH2 q11EdgeS003G002082P03AtanH1 q11EdgeS003G002082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7274337451943e5b : q11EdgeS003G002082P03AtanH0 = N3.frac (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanH0_exact : hsum (-q11EdgeS003G002082P03AtanDown ^ 2) 0 6 = q11EdgeS003G002082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge8 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (-4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P03AtanH0 = N3.frac (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7274337451943e5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P03AtanH1 = N3.frac (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9930829a05deb327
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4469550978810990849001 : Int) * (9552355910831834822521149049669794862315700825635739798426822130395793059889096615198058030833563 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-42694741711209381354619088535490425026992287224070546401286770999037453481613024089793132038275294144066791493095820563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH1) = N3.frac (-42694741711209381354619088535490425026992287224070546401286770999037453481613024089793132038275294144066791493095820563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-42694741711209381354619088535490425026992287224070546401286770999037453481613024089793132038275294144066791493095820563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH1)) = N3.frac (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P03AtanDown ^ 2)) * q11EdgeS003G002082P03AtanH1)) = q11EdgeS003G002082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P03AtanDown ^ 2) 0 5 q11EdgeS003G002082P03AtanH1 q11EdgeS003G002082P03AtanH0 q11EdgeS003G002082P03AtanH1_exact hBridge33
theorem q11EdgeS003G002082P03AtanP0_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d869a153a7d3ed1 : q11EdgeS003G002082P03AtanP1 = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanP1_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP1 = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d869a153a7d3ed1
  have hBridge2 : q11EdgeS003G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge10 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4469550978810990849001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03AtanP0 * (q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4469550978810990849001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4469550978810990849001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P03AtanP0 * (q11EdgeS003G002082P03AtanDown ^ 2)) = q11EdgeS003G002082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03AtanDown ^ 2) 0 q11EdgeS003G002082P03AtanP0 q11EdgeS003G002082P03AtanP1 q11EdgeS003G002082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c207da9443b144c3 : q11EdgeS003G002082P03AtanP2 = N3.frac (19976885952190286369260645903119362782698001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanP2_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP2 = N3.frac (19976885952190286369260645903119362782698001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c207da9443b144c3
  have hBridge2 : q11EdgeS003G002082P03AtanP1 = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5d869a153a7d3ed1
  have hBridge3 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge10 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4469550978810990849001 : Int) * (4469550978810990849001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19976885952190286369260645903119362782698001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03AtanP1 * (q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (19976885952190286369260645903119362782698001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19976885952190286369260645903119362782698001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19976885952190286369260645903119362782698001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P03AtanP1 * (q11EdgeS003G002082P03AtanDown ^ 2)) = q11EdgeS003G002082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03AtanDown ^ 2) 1 q11EdgeS003G002082P03AtanP1 q11EdgeS003G002082P03AtanP2 q11EdgeS003G002082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21933bfd379a87be : q11EdgeS003G002082P03AtanP3 = N3.frac (89287710161207627382591939671310850185773056265577351704375547001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanP3_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP3 = N3.frac (89287710161207627382591939671310850185773056265577351704375547001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21933bfd379a87be
  have hBridge2 : q11EdgeS003G002082P03AtanP2 = N3.frac (19976885952190286369260645903119362782698001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c207da9443b144c3
  have hBridge3 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge10 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19976885952190286369260645903119362782698001 : Int) * (4469550978810990849001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (89287710161207627382591939671310850185773056265577351704375547001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03AtanP2 * (q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (89287710161207627382591939671310850185773056265577351704375547001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89287710161207627382591939671310850185773056265577351704375547001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (89287710161207627382591939671310850185773056265577351704375547001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P03AtanP2 * (q11EdgeS003G002082P03AtanDown ^ 2)) = q11EdgeS003G002082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03AtanDown ^ 2) 2 q11EdgeS003G002082P03AtanP2 q11EdgeS003G002082P03AtanP3 q11EdgeS003G002082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40ef26d6f80b99d4 : q11EdgeS003G002082P03AtanP4 = N3.frac (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanP4_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP4 = N3.frac (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_40ef26d6f80b99d4
  have hBridge2 : q11EdgeS003G002082P03AtanP3 = N3.frac (89287710161207627382591939671310850185773056265577351704375547001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_21933bfd379a87be
  have hBridge3 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge10 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89287710161207627382591939671310850185773056265577351704375547001 : Int) * (4469550978810990849001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03AtanP3 * (q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P03AtanP3 * (q11EdgeS003G002082P03AtanDown ^ 2)) = q11EdgeS003G002082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03AtanDown ^ 2) 3 q11EdgeS003G002082P03AtanP3 q11EdgeS003G002082P03AtanP4 q11EdgeS003G002082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f51e2141f149c808 : q11EdgeS003G002082P03AtanP5 = N3.frac (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanP5_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP5 = N3.frac (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f51e2141f149c808
  have hBridge2 : q11EdgeS003G002082P03AtanP4 = N3.frac (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_40ef26d6f80b99d4
  have hBridge3 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge10 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (399075972346817604497916372439269501591809204592603489517272811967773216206884769396001 : Int) * (4469550978810990849001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03AtanP4 * (q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P03AtanP4 * (q11EdgeS003G002082P03AtanDown ^ 2)) = q11EdgeS003G002082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03AtanDown ^ 2) 4 q11EdgeS003G002082P03AtanP4 q11EdgeS003G002082P03AtanP5 q11EdgeS003G002082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa6217013ac39c10 : q11EdgeS003G002082P03AtanP6 = N3.frac (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanP6_exact : (q11EdgeS003G002082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P03AtanP6 = N3.frac (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa6217013ac39c10
  have hBridge2 : q11EdgeS003G002082P03AtanP5 = N3.frac (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f51e2141f149c808
  have hBridge3 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66854700499 : Int) * (66854700499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4469550978810990849001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P03AtanDown ^ 2) = (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanDown) := pow_two q11EdgeS003G002082P03AtanDown
  have hBridge10 : (q11EdgeS003G002082P03AtanDown ^ 2) = N3.frac (4469550978810990849001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1783690402822666541000724528890407481665264677584460485918301456911939164411566305450250550832816952964245001 : Int) * (4469550978810990849001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P03AtanP5 * (q11EdgeS003G002082P03AtanDown ^ 2)) = N3.frac (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P03AtanP5 * (q11EdgeS003G002082P03AtanDown ^ 2)) = q11EdgeS003G002082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P03AtanDown ^ 2) 5 q11EdgeS003G002082P03AtanP5 q11EdgeS003G002082P03AtanP6 q11EdgeS003G002082P03AtanP5_exact hBridge19
def q11EdgeS003G002082P03AtanSeries : QI := ⟨((2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Rat) / (45045 * 2 ^ 507)), ((2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G002082P03AtanShifted : QI := ⟨((2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Rat) / (45045 * 2 ^ 507)), ((2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G002082P03AtanPositive : QI := ⟨((521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721 : Rat) / (859165191650390625 * 2 ^ 507)), ((521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G002082P03AtanValue : QI := ⟨((797026379233 : Rat) / 549755813888), ((1594052758469 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_90b4451203eb322d : q11EdgeS003G002082P03AtanSeries.lo = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e6458c8bb8af490 : q11EdgeS003G002082P03AtanSeries.hi = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanSeries_exact : atser q11EdgeS003G002082P03AtanRatio = q11EdgeS003G002082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P03AtanRatio q11EdgeS003G002082P03AtanDown q11EdgeS003G002082P03AtanUp q11EdgeS003G002082P03AtanH0 q11EdgeS003G002082P03AtanP6 q11EdgeS003G002082P03AtanSeries
    q11EdgeS003G002082P03AtanDown_exact q11EdgeS003G002082P03AtanUp_exact q11EdgeS003G002082P03AtanH0_exact q11EdgeS003G002082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03AtanDown = N3.frac (66854700499) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082P03AtanUp = N3.frac (133709400999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P03AtanH0 = N3.frac (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7274337451943e5b
  have hBridge7 : q11EdgeS003G002082P03AtanP6 = N3.frac (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aa6217013ac39c10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66854700499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66854700499 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (66854700499 : Int) * (8695094152401230328760380844072357372387490693394346906682926774326493806565608401097434552645003598361211031637343695597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (581307915369390515308390567267634271615860302881028900145994171054345905878722189449087249934335763837216050739049426353063260002903 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanH0) = N3.frac (581307915369390515308390567267634271615860302881028900145994171054345905878722189449087249934335763837216050739049426353063260002903) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66854700499 : Int) * (7972295185831819793037755441743603576336458124367035384604097648199002855837087737676412762461159314404395371548059914957960094001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) = N3.frac (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) / (13 : Rat)) = N3.frac (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((581307915369390515308390567267634271615860302881028900145994171054345905878722189449087249934335763837216050739049426353063260002903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanH0) - ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) / (13 : Rat))) = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((581307915369390515308390567267634271615860302881028900145994171054345905878722189449087249934335763837216050739049426353063260002903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (532985406938405860447679305456976059444959191559013444586242223958494602677434174638742053411042036084830029134027371599021832260430741606499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2283963981120185536137015225842430899356269020925038010899878685567636896469338348027945185506151789745015193689458464204440496317086061120897647380445613051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanH0) + ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) / (13 : Rat))) = N3.frac (2283963981120185536137015225842430899356269020925038010899878685567636896469338348027945185506151789745015193689458464204440496317086061120897647380445613051) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((133709400999 : Int) * 549755813888 - (66854700499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G002082P03AtanUp - q11EdgeS003G002082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2283963981120185536137015225842430899356269020925038010899878685567636896469338348027945185506151789745015193689458464204440496317086061120897647380445613051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanH0) + ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P03AtanUp - q11EdgeS003G002082P03AtanDown)) = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082P03AtanSeries.lo = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90b4451203eb322d
  have hBridge52 : q11EdgeS003G002082P03AtanSeries.hi = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e6458c8bb8af490
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanH0) - ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) / (13 : Rat))) = q11EdgeS003G002082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanH0) + ((q11EdgeS003G002082P03AtanDown * q11EdgeS003G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P03AtanUp - q11EdgeS003G002082P03AtanDown)) = q11EdgeS003G002082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f3098c83159eb9d9 : q11EdgeS003G002082P03AtanShifted.lo = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d64c855e83c529b : q11EdgeS003G002082P03AtanShifted.hi = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanShifted_exact : atanS q11EdgeS003G002082P03AtanReduced = q11EdgeS003G002082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P03AtanReduced q11EdgeS003G002082P03AtanRatio q11EdgeS003G002082P03AtanIndex q11EdgeS003G002082P03AtanSeries q11EdgeS003G002082P03AtanShifted
    q11EdgeS003G002082P03AtanIndex_exact q11EdgeS003G002082P03AtanRatio_exact q11EdgeS003G002082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03AtanSeries.lo = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90b4451203eb322d
  have hBridge5 : q11EdgeS003G002082P03AtanSeries.hi = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e6458c8bb8af490
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082P03AtanSeries.lo) = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082P03AtanSeries.hi) = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082P03AtanShifted.lo = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3098c83159eb9d9
  have hBridge17 : q11EdgeS003G002082P03AtanShifted.hi = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d64c855e83c529b
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082P03AtanSeries.lo) = q11EdgeS003G002082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082P03AtanSeries.hi) = q11EdgeS003G002082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dbc53e72d96c1c86 : q11EdgeS003G002082P03AtanPositive.lo = N3.frac (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9f7d0904482ac06 : q11EdgeS003G002082P03AtanPositive.hi = N3.frac (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P03AtanPositive_exact : atanP q11EdgeS003G002082P03AtanMagnitude = q11EdgeS003G002082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P03AtanMagnitude q11EdgeS003G002082P03AtanReduced q11EdgeS003G002082P03AtanShifted q11EdgeS003G002082P03AtanPositive
    q11EdgeS003G002082P03AtanReduced_exact q11EdgeS003G002082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03AtanMagnitude = N3.frac (2218145275053622405071) (269744192387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (269744192387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269744192387499999999 rfl
  have hInt7 : (1 : Int) * 269744192387500000000 < (2218145275053622405071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948401082666122405070 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G002082P03AtanShifted.lo = N3.frac (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3098c83159eb9d9
  have hBridge24 : q11EdgeS003G002082P03AtanShifted.hi = N3.frac (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d64c855e83c529b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2283963981137350961362721264668429928557444945759320921463397194538639182266008864382331946047938800049274836736442644393938025776110164400252327655301794811 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P03AtanShifted.hi) = N3.frac (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2283963981116491947266932073229528481769452176833084443702374722396654237857305980431390566675905307314876672379390592102541686631904839823332862341112574981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P03AtanShifted.lo) = N3.frac (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P03AtanPositive.lo = N3.frac (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbc53e72d96c1c86
  have hBridge46 : q11EdgeS003G002082P03AtanPositive.hi = N3.frac (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9f7d0904482ac06
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P03AtanShifted.hi) = q11EdgeS003G002082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P03AtanShifted.lo) = q11EdgeS003G002082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P03AtanValue_exact : atanI q11EdgeS003G002082P03AtanArgument = q11EdgeS003G002082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P03AtanArgument q11EdgeS003G002082P03AtanMagnitude q11EdgeS003G002082P03AtanPositive q11EdgeS003G002082P03AtanValue
    q11EdgeS003G002082P03AtanMagnitude_exact q11EdgeS003G002082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03AtanArgument = N3.frac (2218145275053622405071) (269744192387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (269744192387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269744192387499999999 rfl
  have hInt7 : (0 : Int) * 269744192387500000000 ≤ (2218145275053622405071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218145275053622405071 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P03AtanPositive.lo = N3.frac (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbc53e72d96c1c86
  have hBridge10 : q11EdgeS003G002082P03AtanPositive.hi = N3.frac (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9f7d0904482ac06
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1594052758466 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 283393727866179580103757152122443865861816912642641591080201105653158945568487751405630881593228309743416215898671204006724626260739322377416024421264465742201263275114496 rfl
  have hInt13 : (521900051713792516880086490230546571661228734132262135937365802452131476880844292658933327999265995213578634272400080040953738594290674547592935571238047288754667229788721 : Int) * 1099511627776 < ((1594052758466 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76591330563219127256458008750601065318843831898398090175352750977432721567861285031666240742758879609273458628980024993788536144312942100335888482210734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P03AtanPositive.lo) = N3.frac (1594052758466) 1099511627776 := root129_rdn_cert (1594052758466 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1594052758469 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 868844276545897271810513232382334458018929475571187351886723621487397852317708114567938424848196502250533258727699313610383523798722324200017874995007210190240871350271 rfl
  have hInt17 : (521900051714190371002060617324735600239609872210153294388454623908257713808101044561389825217623550117414254793844344988026107620161606713731202854862681853140191931024847 : Int) * 1099511627776 ≤ (1594052758469 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359116214152852810088404647640662596722641815065468493903667133009104269284031328322729183911138992850439141268923529686902778881253542153551895028480192789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G002082P03AtanPositive.hi) = N3.frac (1594052758469) 1099511627776 := root129_rup_cert (1594052758469 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P03AtanValue.lo = N3.frac (797026379233) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G002082P03AtanValue.hi = N3.frac (1594052758469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1594052758466 : Int) * 549755813888 = (797026379233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P03AtanPositive.lo) = q11EdgeS003G002082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1594052758469 : Int) * 1099511627776 = (1594052758469 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P03AtanPositive.hi) = q11EdgeS003G002082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P03 : EV := ⟨⟨((-486707238099 : Rat) / 1099511627776), ((-486707238091 : Rat) / 1099511627776)⟩, ⟨((628950485201 : Rat) / 1099511627776), ((1257900970409 : Rat) / 2199023255552)⟩, ⟨((797026379233 : Rat) / 549755813888), ((1594052758469 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082P03AtU_exact : edge q11EdgeS003G002082P03U q11EdgeS003G002082Y = q11EdgeS003G002082P03 := by
  refine q11Edge082_exact q11EdgeS003G002082P03U q11EdgeS003G002082Y q11EdgeS003G002082P03LogArgument q11EdgeS003G002082P03AtanArgument q11EdgeS003G002082P03LogValue q11EdgeS003G002082P03AtanValue q11EdgeS003G002082P03
    q11EdgeS003G002082P03LogArgument_exact q11EdgeS003G002082P03AtanArgument_exact q11EdgeS003G002082P03LogValue_exact q11EdgeS003G002082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P03U = N3.frac (2218145275053622405071) (1261100006380776051250) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (1261100006380776051250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261100006380776051249 rfl
  have hInt18 : (0 : Int) * 1261100006380776051250 ≤ (2218145275053622405071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2218145275053622405071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P03LogValue.lo = N3.frac (628950485201) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G002082P03LogValue.hi = N3.frac (1257900970409) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (628950485201 : Int) * (1099511627776 : Int) = (628950485201 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) = N3.frac (628950485201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1257900970409 : Int) * (2199023255552 : Int) = (1257900970409 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) = N3.frac (1257900970409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P03AtanValue.lo = N3.frac (797026379233) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G002082P03AtanValue.hi = N3.frac (1594052758469) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((628950485201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470561142575 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) - (1 : Rat)) = N3.frac (-470561142575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55463764832162042503360203980800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2218145275053622405071 : Int) * (-470561142575 : Int) * (55463764832162042503360203980800 : Int) = (-41750919001062808132913169359913 : Int) * 1261100006380776051250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) - (1 : Rat))) = N3.frac (-41750919001062808132913169359913) (55463764832162042503360203980800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (797026379233 : Int) * (4333106627512659570575015936 : Int) = (1343707731110868041804921875 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.lo) = N3.frac (1343707731110868041804921875) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55463764832162042503360203980800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55463764832162042503360203980800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41750919001062808132913169359913 : Int) * 4333106627512659570575015936 + (1343707731110868041804921875 : Int) * 55463764832162042503360203980800) * (55463764832162042503360203980800 : Int) = (-24551460042843697197810169359913 : Int) * 55463764832162042503360203980800 * 4333106627512659570575015936 := rfl
  have hBridge57 : ((q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.lo)) = N3.frac (-24551460042843697197810169359913) (55463764832162042503360203980800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1257900970409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941122285143 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) - (1 : Rat)) = N3.frac (-941122285143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261100006380776051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2773188241608102125168010199040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2218145275053622405071 : Int) * (-941122285143 : Int) * (2773188241608102125168010199040000 : Int) = (-2087545950037613389720283111160153 : Int) * 1261100006380776051250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2087545950037613389720283111160153) (2773188241608102125168010199040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1594052758469 : Int) * (8666213255025319141150031872 : Int) = (2687415462226793787217109375 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.hi) = N3.frac (2687415462226793787217109375) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2773188241608102125168010199040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2773188241608102125168010199040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2087545950037613389720283111160153 : Int) * 8666213255025319141150031872 + (2687415462226793787217109375 : Int) * 2773188241608102125168010199040000) * (2773188241608102125168010199040000 : Int) = (-1227573002125039377810808111160153 : Int) * 2773188241608102125168010199040000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.hi)) = N3.frac (-1227573002125039377810808111160153) (2773188241608102125168010199040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55463764832162042503360203980800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-486707238099 : Int) * 55463764832162042503360203980800 ≤ (-24551460042843697197810169359913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49537787726783630880250592755712 rfl
  have hInt80 : (-24551460042843697197810169359913 : Int) * 1099511627776 < ((-486707238099 : Int)+1) * 55463764832162042503360203980800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5925977105378411623109611225087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.lo))) = N3.frac (-486707238099) 1099511627776 := root129_rdn_cert (-486707238099 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2773188241608102125168010199040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-486707238091 : Int)-1) * 2773188241608102125168010199040000 < (-1227573002125039377810808111160153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916228605538043778361812972470271 rfl
  have hInt84 : (-1227573002125039377810808111160153 : Int) * 1099511627776 ≤ (-486707238091 : Int) * 2773188241608102125168010199040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856959636070058346806197226569728 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.hi))) = N3.frac (-486707238091) 1099511627776 := root129_rup_cert (-486707238091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P03.g.lo = N3.frac (-486707238099) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-486707238099 : Int) * 1099511627776 = (-486707238099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.lo))) = q11EdgeS003G002082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P03.g.hi = N3.frac (-486707238091) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-486707238091 : Int) * 1099511627776 = (-486707238091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P03AtanValue.hi))) = q11EdgeS003G002082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P03.l.lo = N3.frac (628950485201) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (628950485201 : Int) * 1099511627776 = (628950485201 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.lo) = q11EdgeS003G002082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P03.l.hi = N3.frac (1257900970409) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1257900970409 : Int) * 2199023255552 = (1257900970409 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P03LogValue.hi) = q11EdgeS003G002082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P03.a.lo = N3.frac (797026379233) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797026379233 : Int) * 549755813888 = (797026379233 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G002082P03AtanValue.lo = q11EdgeS003G002082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P03.a.hi = N3.frac (1594052758469) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1594052758469 : Int) * 1099511627776 = (1594052758469 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082P03AtanValue.hi = q11EdgeS003G002082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P03_exact : edge (q11EdgeS003G002082X - pinnedEdge 3) q11EdgeS003G002082Y = q11EdgeS003G002082P03 := by
  rw [q11EdgeS003G002082P03U_exact]
  exact q11EdgeS003G002082P03AtU_exact

end Li2Lean.P0.Q11Data
end
