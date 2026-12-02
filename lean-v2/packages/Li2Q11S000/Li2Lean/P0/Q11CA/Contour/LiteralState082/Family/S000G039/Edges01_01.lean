/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G039.Coordinates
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
def q11EdgeS000G039082P01U : Rat := ((5077294118682666718463 : Rat) / 2502296042112211122500)
def q11EdgeS000G039082P01LogArgument : Rat := ((25809017253711213221634762649765040905082369 : Rat) / 6261485482370436659412845626012710006250000)
def q11EdgeS000G039082P01AtanArgument : Rat := ((5077294118682666718463 : Rat) / 173498374925000000000)
theorem q11EdgeS000G039082P01U_exact : q11EdgeS000G039082X - pinnedEdge 1 = q11EdgeS000G039082P01U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (12 : Int) * 5004592084224422245000) * (2502296042112211122500 : Int) = (5077294118682666718463 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 1) = N3.frac (5077294118682666718463) (2502296042112211122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P01U = N3.frac (5077294118682666718463) (2502296042112211122500) := rfl
  have hInt9 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5077294118682666718463 : Int) * 2502296042112211122500 = (5077294118682666718463 : Int) * 2502296042112211122500 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 1) = q11EdgeS000G039082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P01LogArgument_exact : q11EdgeS000G039082P01U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P01LogArgument := by
  have hBridge1 : q11EdgeS000G039082P01U = N3.frac (5077294118682666718463) (2502296042112211122500) := rfl
  have hInt2 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5077294118682666718463 : Int) * (5077294118682666718463 : Int) * (6261485482370436659412845626012710006250000 : Int) = (25778915567609597352879137649765040905082369 : Int) * 2502296042112211122500 * 2502296042112211122500 := rfl
  have hBridge6 : (q11EdgeS000G039082P01U * q11EdgeS000G039082P01U) = N3.frac (25778915567609597352879137649765040905082369) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01U ^ 2) = (q11EdgeS000G039082P01U * q11EdgeS000G039082P01U) := pow_two q11EdgeS000G039082P01U
  have hBridge8 : (q11EdgeS000G039082P01U ^ 2) = N3.frac (25778915567609597352879137649765040905082369) (6261485482370436659412845626012710006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25778915567609597352879137649765040905082369 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 6261485482370436659412845626012710006250000) * (6261485482370436659412845626012710006250000 : Int) = (25809017253711213221634762649765040905082369 : Int) * 6261485482370436659412845626012710006250000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P01U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (25809017253711213221634762649765040905082369) (6261485482370436659412845626012710006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P01LogArgument = N3.frac (25809017253711213221634762649765040905082369) (6261485482370436659412845626012710006250000) := rfl
  have hInt23 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25809017253711213221634762649765040905082369 : Int) * 6261485482370436659412845626012710006250000 = (25809017253711213221634762649765040905082369 : Int) * 6261485482370436659412845626012710006250000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P01U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P01AtanArgument_exact : q11EdgeS000G039082P01U / q11EdgeS000G039082Y = q11EdgeS000G039082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P01U = N3.frac (5077294118682666718463) (2502296042112211122500) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5077294118682666718463 : Int) * 1000918416844884449 * (173498374925000000000 : Int) = (5077294118682666718463 : Int) * 2502296042112211122500 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P01U / q11EdgeS000G039082Y) = N3.frac (5077294118682666718463) (173498374925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P01AtanArgument = N3.frac (5077294118682666718463) (173498374925000000000) := rfl
  have hInt10 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077294118682666718463 : Int) * 173498374925000000000 = (5077294118682666718463 : Int) * 173498374925000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P01U / q11EdgeS000G039082Y) = q11EdgeS000G039082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P01LogK : Int := 2
def q11EdgeS000G039082P01LogDown : Rat := ((566505237691 : Rat) / 549755813888)
def q11EdgeS000G039082P01LogUp : Rat := ((1133010475383 : Rat) / 1099511627776)
def q11EdgeS000G039082P01LogY : Rat := ((16749423803 : Rat) / 1116261051579)
theorem q11EdgeS000G039082P01LogK_exact : logRed q11EdgeS000G039082P01LogArgument = q11EdgeS000G039082P01LogK := by
  have hBridge1 : q11EdgeS000G039082P01LogArgument = N3.frac (25809017253711213221634762649765040905082369) (6261485482370436659412845626012710006250000) := rfl
  have hInt2 : (6261485482370436659412845626012710006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2217710887473945454601108250803730905762271 : Int) * 25809017253711213221634762649765040905082369 + (9141111756900510885536546703446308973742718 : Int) * 6261485482370436659412845626012710006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P01LogArgument.num = (25809017253711213221634762649765040905082369 : Int) ∧ q11EdgeS000G039082P01LogArgument.den = (6261485482370436659412845626012710006250000 : Nat) := N3.canonical hInt2 (-2217710887473945454601108250803730905762271) (9141111756900510885536546703446308973742718) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25809017253711213221634762649765040905082369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25809017253711213221634762649765040905082369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25809017253711213221634762649765040905082369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6261485482370436659412845626012710006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6261485482370436659412845626012710006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6261485482370436659412845626012710006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25809017253711213221634762649765040905082369 : Int) * 1 * (25045941929481746637651382504050840025000000 : Int) = (25809017253711213221634762649765040905082369 : Int) * 6261485482370436659412845626012710006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P01LogArgument / pow2z (2 : Int)) = N3.frac (25809017253711213221634762649765040905082369) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25809017253711213221634762649765040905082369 : Int) * 3 ≤ (4 : Int) * 25045941929481746637651382504050840025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22756715956793346885701242066908237384752893 rfl
  have hBridge42 : (q11EdgeS000G039082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt45 : (2 : Int) * 25045941929481746637651382504050840025000000 ≤ (25809017253711213221634762649765040905082369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27335167902170146389601522941193442665247107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25809017253711213221634762649765040905082369 : Int) - (Nat.log2 6261485482370436659412845626012710006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G039082P01LogDown_exact : rdn (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK) = q11EdgeS000G039082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogArgument = N3.frac (25809017253711213221634762649765040905082369) (6261485482370436659412845626012710006250000) := rfl
  have hInt10 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25809017253711213221634762649765040905082369 : Int) * 1 * (25045941929481746637651382504050840025000000 : Int) = (25809017253711213221634762649765040905082369 : Int) * 6261485482370436659412845626012710006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK) = N3.frac (25809017253711213221634762649765040905082369) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25045941929481746637651382504050840025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133010475382 : Int) * 25045941929481746637651382504050840025000000 ≤ (25809017253711213221634762649765040905082369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14805147526377949886407312064657085998281344 rfl
  have hInt18 : (25809017253711213221634762649765040905082369 : Int) * 1099511627776 < ((1133010475382 : Int)+1) * 25045941929481746637651382504050840025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10240794403103796751244070439393754026718655 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK)) = N3.frac (1133010475382) 1099511627776 := root129_rdn_cert (1133010475382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P01LogDown = N3.frac (566505237691) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133010475382 : Int) * 549755813888 = (566505237691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK)) = q11EdgeS000G039082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P01LogUp_exact : rup (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK) = q11EdgeS000G039082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogArgument = N3.frac (25809017253711213221634762649765040905082369) (6261485482370436659412845626012710006250000) := rfl
  have hInt10 : (6261485482370436659412845626012710006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25809017253711213221634762649765040905082369 : Int) * 1 * (25045941929481746637651382504050840025000000 : Int) = (25809017253711213221634762649765040905082369 : Int) * 6261485482370436659412845626012710006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK) = N3.frac (25809017253711213221634762649765040905082369) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25045941929481746637651382504050840025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133010475383 : Int)-1) * 25045941929481746637651382504050840025000000 < (25809017253711213221634762649765040905082369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14805147526377949886407312064657085998281343 rfl
  have hInt18 : (25809017253711213221634762649765040905082369 : Int) * 1099511627776 ≤ (1133010475383 : Int) * 25045941929481746637651382504050840025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10240794403103796751244070439393754026718656 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK)) = N3.frac (1133010475383) 1099511627776 := root129_rup_cert (1133010475383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P01LogUp = N3.frac (1133010475383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133010475383 : Int) * 1099511627776 = (1133010475383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P01LogArgument / pow2z q11EdgeS000G039082P01LogK)) = q11EdgeS000G039082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P01LogY_exact : logCoordinate q11EdgeS000G039082P01LogDown = q11EdgeS000G039082P01LogY := by
  have hBridge1 : q11EdgeS000G039082P01LogDown = N3.frac (566505237691) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566505237691 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16749423803 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P01LogDown - (1 : Rat)) = N3.frac (16749423803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566505237691 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116261051579 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P01LogDown + (1 : Rat)) = N3.frac (1116261051579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16749423803 : Int) * 549755813888 * (1116261051579 : Int) = (16749423803 : Int) * 549755813888 * (1116261051579 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P01LogDown - (1 : Rat)) / (q11EdgeS000G039082P01LogDown + (1 : Rat))) = N3.frac (16749423803) (1116261051579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P01LogDown = ((q11EdgeS000G039082P01LogDown - (1 : Rat)) / (q11EdgeS000G039082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P01LogDown = N3.frac (16749423803) (1116261051579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt23 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16749423803 : Int) * 1116261051579 = (16749423803 : Int) * 1116261051579 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P01LogDown = q11EdgeS000G039082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P01LogH0 : Rat := ((165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756 : Rat) / 165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055)
def q11EdgeS000G039082P01LogH1 : Rat := ((44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389 : Rat) / 132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855)
def q11EdgeS000G039082P01LogH2 : Rat := ((21284191856491124365198303736475223869352259639916289324887424221002020256 : Rat) / 106403844414914929212497048292863929774747366473794820724621921558287308655)
def q11EdgeS000G039082P01LogH3 : Rat := ((17081729124522360965337225656855167704137015942215 : Rat) / 119551164794513800306193452608112566524947535274237)
def q11EdgeS000G039082P01LogH4 : Rat := ((1523216775197155156574548 : Rat) / 13706426087994803882325651)
def q11EdgeS000G039082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P01LogP1 : Rat := ((280543197732502982809 : Rat) / 1246038735272254898393241)
def q11EdgeS000G039082P01LogP2 : Rat := ((78704485793978266755106420570082149530481 : Rat) / 1552612529798880523457057826079383980843474484081)
def q11EdgeS000G039082P01LogP3 : Rat := ((22080008120535016908534018350592743381725597445000691364501129 : Rat) / 1934615352998453258409037241688435086813588481341724013174944028332496521)
def q11EdgeS000G039082P01LogP4 : Rat := ((6194396084094526802708031981766373442565817324259819452618034789333698248748091361 : Rat) / 2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561)
def q11EdgeS000G039082P01LogP5 : Rat := ((1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049 : Rat) / 3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201)
def q11EdgeS000G039082P01LogP6 : Rat := ((487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641 : Rat) / 3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441)
theorem q11EdgeS000G039082P01LogH6_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 6 0 = q11EdgeS000G039082P01LogH6 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P01LogH5_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 5 1 = q11EdgeS000G039082P01LogH5 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280543197732502982809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246038735272254898393241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH6)) = q11EdgeS000G039082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 5 0 q11EdgeS000G039082P01LogH6 q11EdgeS000G039082P01LogH5 q11EdgeS000G039082P01LogH6_exact hBridge32
theorem q11EdgeS000G039082P01LogH4_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 4 2 = q11EdgeS000G039082P01LogH4 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH4 = N3.frac (1523216775197155156574548) (13706426087994803882325651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13706426087994803882325651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280543197732502982809 : Int) * (1 : Int) * (13706426087994803882325651 : Int) = (280543197732502982809 : Int) * 1246038735272254898393241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH5) = N3.frac (280543197732502982809) (13706426087994803882325651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13706426087994803882325651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13706426087994803882325651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13706426087994803882325651 + (280543197732502982809 : Int) * 9) * (13706426087994803882325651 : Int) = (1523216775197155156574548 : Int) * 9 * 13706426087994803882325651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH5)) = N3.frac (1523216775197155156574548) (13706426087994803882325651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13706426087994803882325651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13706426087994803882325651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1523216775197155156574548 : Int) * 13706426087994803882325651 = (1523216775197155156574548 : Int) * 13706426087994803882325651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH5)) = q11EdgeS000G039082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 4 1 q11EdgeS000G039082P01LogH5 q11EdgeS000G039082P01LogH4 q11EdgeS000G039082P01LogH5_exact hBridge32
theorem q11EdgeS000G039082P01LogH3_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 3 3 = q11EdgeS000G039082P01LogH3 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH3 = N3.frac (17081729124522360965337225656855167704137015942215) (119551164794513800306193452608112566524947535274237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P01LogH4 = N3.frac (1523216775197155156574548) (13706426087994803882325651) := rfl
  have hInt19 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13706426087994803882325651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17078737827787685758027636086873223789278219324891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280543197732502982809 : Int) * (1523216775197155156574548 : Int) * (17078737827787685758027636086873223789278219324891 : Int) = (427328104953601044227081425991987836970945332 : Int) * 1246038735272254898393241 * 13706426087994803882325651 := rfl
  have hBridge23 : ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH4) = N3.frac (427328104953601044227081425991987836970945332) (17078737827787685758027636086873223789278219324891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17078737827787685758027636086873223789278219324891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119551164794513800306193452608112566524947535274237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17078737827787685758027636086873223789278219324891 + (427328104953601044227081425991987836970945332 : Int) * 7) * (119551164794513800306193452608112566524947535274237 : Int) = (17081729124522360965337225656855167704137015942215 : Int) * 7 * 17078737827787685758027636086873223789278219324891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH4)) = N3.frac (17081729124522360965337225656855167704137015942215) (119551164794513800306193452608112566524947535274237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119551164794513800306193452608112566524947535274237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119551164794513800306193452608112566524947535274237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17081729124522360965337225656855167704137015942215 : Int) * 119551164794513800306193452608112566524947535274237 = (17081729124522360965337225656855167704137015942215 : Int) * 119551164794513800306193452608112566524947535274237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH4)) = q11EdgeS000G039082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 3 2 q11EdgeS000G039082P01LogH4 q11EdgeS000G039082P01LogH3 q11EdgeS000G039082P01LogH4_exact hBridge32
theorem q11EdgeS000G039082P01LogH2_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 2 4 = q11EdgeS000G039082P01LogH2 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH2 = N3.frac (21284191856491124365198303736475223869352259639916289324887424221002020256) (106403844414914929212497048292863929774747366473794820724621921558287308655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P01LogH3 = N3.frac (17081729124522360965337225656855167704137015942215) (119551164794513800306193452608112566524947535274237) := rfl
  have hInt19 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119551164794513800306193452608112566524947535274237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21280768882982985842499409658572785954949473294758964144924384311657461731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280543197732502982809 : Int) * (17081729124522360965337225656855167704137015942215 : Int) * (21280768882982985842499409658572785954949473294758964144924384311657461731 : Int) = (684594701627704539778815580487582880557269031465035992607981868911705 : Int) * 1246038735272254898393241 * 119551164794513800306193452608112566524947535274237 := rfl
  have hBridge23 : ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH3) = N3.frac (684594701627704539778815580487582880557269031465035992607981868911705) (21280768882982985842499409658572785954949473294758964144924384311657461731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21280768882982985842499409658572785954949473294758964144924384311657461731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106403844414914929212497048292863929774747366473794820724621921558287308655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21280768882982985842499409658572785954949473294758964144924384311657461731 + (684594701627704539778815580487582880557269031465035992607981868911705 : Int) * 5) * (106403844414914929212497048292863929774747366473794820724621921558287308655 : Int) = (21284191856491124365198303736475223869352259639916289324887424221002020256 : Int) * 5 * 21280768882982985842499409658572785954949473294758964144924384311657461731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH3)) = N3.frac (21284191856491124365198303736475223869352259639916289324887424221002020256) (106403844414914929212497048292863929774747366473794820724621921558287308655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106403844414914929212497048292863929774747366473794820724621921558287308655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106403844414914929212497048292863929774747366473794820724621921558287308655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21284191856491124365198303736475223869352259639916289324887424221002020256 : Int) * 106403844414914929212497048292863929774747366473794820724621921558287308655 = (21284191856491124365198303736475223869352259639916289324887424221002020256 : Int) * 106403844414914929212497048292863929774747366473794820724621921558287308655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH3)) = q11EdgeS000G039082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 2 3 q11EdgeS000G039082P01LogH3 q11EdgeS000G039082P01LogH2 q11EdgeS000G039082P01LogH3_exact hBridge32
theorem q11EdgeS000G039082P01LogH1_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 1 5 = q11EdgeS000G039082P01LogH1 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH1 = N3.frac (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389) (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P01LogH2 = N3.frac (21284191856491124365198303736475223869352259639916289324887424221002020256) (106403844414914929212497048292863929774747366473794820724621921558287308655) := rfl
  have hInt19 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106403844414914929212497048292863929774747366473794820724621921558287308655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280543197732502982809 : Int) * (21284191856491124365198303736475223869352259639916289324887424221002020256 : Int) * (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) = (5971135244572119253096103535149738935354064614782749324563795865602224426093931492335037779104 : Int) * 1246038735272254898393241 * 106403844414914929212497048292863929774747366473794820724621921558287308655 := rfl
  have hBridge23 : ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH2) = N3.frac (5971135244572119253096103535149738935354064614782749324563795865602224426093931492335037779104) (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 + (5971135244572119253096103535149738935354064614782749324563795865602224426093931492335037779104 : Int) * 3) * (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) = (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389 : Int) * 3 * 132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH2)) = N3.frac (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389) (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389 : Int) * 132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 = (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389 : Int) * 132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH2)) = q11EdgeS000G039082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 1 4 q11EdgeS000G039082P01LogH2 q11EdgeS000G039082P01LogH1 q11EdgeS000G039082P01LogH2_exact hBridge32
theorem q11EdgeS000G039082P01LogH0_exact : hsum (q11EdgeS000G039082P01LogY ^ 2) 0 6 = q11EdgeS000G039082P01LogH0 := by
  have hBridge1 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt2 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge6 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge8 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P01LogH0 = N3.frac (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756) (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P01LogH1 = N3.frac (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389) (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855) := rfl
  have hInt19 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (280543197732502982809 : Int) * (44200408376200032578715514823223565229062466918623389718958810536062043318431864849180335615379389 : Int) * (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) = (12400123906941666828079436750760119528956537657004978943213156260355922358381507382899683793528450914979732016679923701 : Int) * 1246038735272254898393241 * 132583311722866381378387256159065246470381338562025820908902740220589323282017312753064001732800855 := rfl
  have hBridge23 : ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH1) = N3.frac (12400123906941666828079436750760119528956537657004978943213156260355922358381507382899683793528450914979732016679923701) (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 + (12400123906941666828079436750760119528956537657004978943213156260355922358381507382899683793528450914979732016679923701 : Int) * 1) * (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) = (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756 : Int) * 1 * 165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH1)) = N3.frac (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756) (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756 : Int) * 165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 = (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756 : Int) * 165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P01LogY ^ 2) * q11EdgeS000G039082P01LogH1)) = q11EdgeS000G039082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 0 5 q11EdgeS000G039082P01LogH1 q11EdgeS000G039082P01LogH0 q11EdgeS000G039082P01LogH1_exact hBridge32
theorem q11EdgeS000G039082P01LogP0_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P01LogP0 := by
  have hBridge1 : q11EdgeS000G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P01LogP1_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P01LogP1 := by
  have hBridge1 : q11EdgeS000G039082P01LogP1 = N3.frac (280543197732502982809) (1246038735272254898393241) := rfl
  have hBridge2 : q11EdgeS000G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt4 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge8 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge10 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (280543197732502982809 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1 * 1246038735272254898393241 := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogP0 * (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (280543197732502982809 : Int) * 1246038735272254898393241 = (280543197732502982809 : Int) * 1246038735272254898393241 := rfl
  have hBridge19 : (q11EdgeS000G039082P01LogP0 * (q11EdgeS000G039082P01LogY ^ 2)) = q11EdgeS000G039082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 0 q11EdgeS000G039082P01LogP0 q11EdgeS000G039082P01LogP1 q11EdgeS000G039082P01LogP0_exact hBridge19
theorem q11EdgeS000G039082P01LogP2_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P01LogP2 := by
  have hBridge1 : q11EdgeS000G039082P01LogP2 = N3.frac (78704485793978266755106420570082149530481) (1552612529798880523457057826079383980843474484081) := rfl
  have hBridge2 : q11EdgeS000G039082P01LogP1 = N3.frac (280543197732502982809) (1246038735272254898393241) := rfl
  have hBridge3 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt4 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge8 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge10 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge9.trans hBridge8
  have hInt11 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1552612529798880523457057826079383980843474484081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (280543197732502982809 : Int) * (280543197732502982809 : Int) * (1552612529798880523457057826079383980843474484081 : Int) = (78704485793978266755106420570082149530481 : Int) * 1246038735272254898393241 * 1246038735272254898393241 := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogP1 * (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (78704485793978266755106420570082149530481) (1552612529798880523457057826079383980843474484081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1552612529798880523457057826079383980843474484081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1552612529798880523457057826079383980843474484081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78704485793978266755106420570082149530481 : Int) * 1552612529798880523457057826079383980843474484081 = (78704485793978266755106420570082149530481 : Int) * 1552612529798880523457057826079383980843474484081 := rfl
  have hBridge19 : (q11EdgeS000G039082P01LogP1 * (q11EdgeS000G039082P01LogY ^ 2)) = q11EdgeS000G039082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 1 q11EdgeS000G039082P01LogP1 q11EdgeS000G039082P01LogP2 q11EdgeS000G039082P01LogP1_exact hBridge19
theorem q11EdgeS000G039082P01LogP3_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P01LogP3 := by
  have hBridge1 : q11EdgeS000G039082P01LogP3 = N3.frac (22080008120535016908534018350592743381725597445000691364501129) (1934615352998453258409037241688435086813588481341724013174944028332496521) := rfl
  have hBridge2 : q11EdgeS000G039082P01LogP2 = N3.frac (78704485793978266755106420570082149530481) (1552612529798880523457057826079383980843474484081) := rfl
  have hBridge3 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt4 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge8 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge10 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge9.trans hBridge8
  have hInt11 : (1552612529798880523457057826079383980843474484081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1934615352998453258409037241688435086813588481341724013174944028332496521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78704485793978266755106420570082149530481 : Int) * (280543197732502982809 : Int) * (1934615352998453258409037241688435086813588481341724013174944028332496521 : Int) = (22080008120535016908534018350592743381725597445000691364501129 : Int) * 1552612529798880523457057826079383980843474484081 * 1246038735272254898393241 := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogP2 * (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (22080008120535016908534018350592743381725597445000691364501129) (1934615352998453258409037241688435086813588481341724013174944028332496521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1934615352998453258409037241688435086813588481341724013174944028332496521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1934615352998453258409037241688435086813588481341724013174944028332496521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22080008120535016908534018350592743381725597445000691364501129 : Int) * 1934615352998453258409037241688435086813588481341724013174944028332496521 = (22080008120535016908534018350592743381725597445000691364501129 : Int) * 1934615352998453258409037241688435086813588481341724013174944028332496521 := rfl
  have hBridge19 : (q11EdgeS000G039082P01LogP2 * (q11EdgeS000G039082P01LogY ^ 2)) = q11EdgeS000G039082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 2 q11EdgeS000G039082P01LogP2 q11EdgeS000G039082P01LogP3 q11EdgeS000G039082P01LogP2_exact hBridge19
theorem q11EdgeS000G039082P01LogP4_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P01LogP4 := by
  have hBridge1 : q11EdgeS000G039082P01LogP4 = N3.frac (6194396084094526802708031981766373442565817324259819452618034789333698248748091361) (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561) := rfl
  have hBridge2 : q11EdgeS000G039082P01LogP3 = N3.frac (22080008120535016908534018350592743381725597445000691364501129) (1934615352998453258409037241688435086813588481341724013174944028332496521) := rfl
  have hBridge3 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt4 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge8 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge10 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge9.trans hBridge8
  have hInt11 : (1934615352998453258409037241688435086813588481341724013174944028332496521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22080008120535016908534018350592743381725597445000691364501129 : Int) * (280543197732502982809 : Int) * (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 : Int) = (6194396084094526802708031981766373442565817324259819452618034789333698248748091361 : Int) * 1934615352998453258409037241688435086813588481341724013174944028332496521 * 1246038735272254898393241 := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogP3 * (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (6194396084094526802708031981766373442565817324259819452618034789333698248748091361) (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6194396084094526802708031981766373442565817324259819452618034789333698248748091361 : Int) * 2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 = (6194396084094526802708031981766373442565817324259819452618034789333698248748091361 : Int) * 2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 := rfl
  have hBridge19 : (q11EdgeS000G039082P01LogP3 * (q11EdgeS000G039082P01LogY ^ 2)) = q11EdgeS000G039082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 3 q11EdgeS000G039082P01LogP3 q11EdgeS000G039082P01LogP4 q11EdgeS000G039082P01LogP3_exact hBridge19
theorem q11EdgeS000G039082P01LogP5_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P01LogP5 := by
  have hBridge1 : q11EdgeS000G039082P01LogP5 = N3.frac (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049) (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201) := rfl
  have hBridge2 : q11EdgeS000G039082P01LogP4 = N3.frac (6194396084094526802708031981766373442565817324259819452618034789333698248748091361) (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561) := rfl
  have hBridge3 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt4 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge8 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge10 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge9.trans hBridge8
  have hInt11 : (2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6194396084094526802708031981766373442565817324259819452618034789333698248748091361 : Int) * (280543197732502982809 : Int) * (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 : Int) = (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049 : Int) * 2410605667688479661425222839255731754006933428400469471070958913101624059673042050055709122414561 * 1246038735272254898393241 := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogP4 * (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049) (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049 : Int) * 3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 = (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049 : Int) * 3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 := rfl
  have hBridge19 : (q11EdgeS000G039082P01LogP4 * (q11EdgeS000G039082P01LogY ^ 2)) = q11EdgeS000G039082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 4 q11EdgeS000G039082P01LogP4 q11EdgeS000G039082P01LogP5 q11EdgeS000G039082P01LogP4_exact hBridge19
theorem q11EdgeS000G039082P01LogP6_exact : (q11EdgeS000G039082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P01LogP6 := by
  have hBridge1 : q11EdgeS000G039082P01LogP6 = N3.frac (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641) (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441) := rfl
  have hBridge2 : q11EdgeS000G039082P01LogP5 = N3.frac (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049) (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201) := rfl
  have hBridge3 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hInt4 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge8 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge10 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge9.trans hBridge8
  have hInt11 : (3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1737795685453573007733529634638015398059346322319898444203578406807409333871756702930137688978144413049 : Int) * (280543197732502982809 : Int) * (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 : Int) = (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641 : Int) * 3003708037406682772518210873083204345529486209487616015658777366634289454682650305600848197958914444266937929777202382201 * 1246038735272254898393241 := rfl
  have hBridge15 : (q11EdgeS000G039082P01LogP5 * (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641) (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641 : Int) * 3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 = (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641 : Int) * 3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 := rfl
  have hBridge19 : (q11EdgeS000G039082P01LogP5 * (q11EdgeS000G039082P01LogY ^ 2)) = q11EdgeS000G039082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01LogY ^ 2) 5 q11EdgeS000G039082P01LogP5 q11EdgeS000G039082P01LogP6 q11EdgeS000G039082P01LogP5_exact hBridge19
def q11EdgeS000G039082P01LogPositive : QI := ⟨((778622722923 : Rat) / 549755813888), ((194655680731 : Rat) / 137438953472)⟩
theorem q11EdgeS000G039082P01LogPositive_exact : logPos q11EdgeS000G039082P01LogArgument q11EdgeS000G039082P01LogK = q11EdgeS000G039082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P01LogArgument q11EdgeS000G039082P01LogK q11EdgeS000G039082P01LogDown q11EdgeS000G039082P01LogUp q11EdgeS000G039082P01LogY q11EdgeS000G039082P01LogH0 q11EdgeS000G039082P01LogP6 q11EdgeS000G039082P01LogPositive
    q11EdgeS000G039082P01LogDown_exact q11EdgeS000G039082P01LogUp_exact q11EdgeS000G039082P01LogY_exact q11EdgeS000G039082P01LogH0_exact q11EdgeS000G039082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01LogDown = N3.frac (566505237691) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P01LogUp = N3.frac (1133010475383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P01LogY = N3.frac (16749423803) (1116261051579) := rfl
  have hBridge7 : q11EdgeS000G039082P01LogH0 = N3.frac (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756) (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055) := rfl
  have hBridge8 : q11EdgeS000G039082P01LogP6 = N3.frac (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641) (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566505237691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566505237690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116261051579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116261051578 rfl
  have hInt15 : (0 : Int) * 1116261051579 ≤ (16749423803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16749423803 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G039082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16749423803 : Int) * (165216342181274494155329677456326999123650698059475885840175968321146275929904148315429550571533822885596565869762810944756 : Int) * (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) = (2767278534375631953282063278899315932073235142334951311995954017506781382305142501302898066512440867259597266234062623602285064427068 : Int) * 1116261051579 * 165203942057367552488501598019576239004121741521818880861232755164885920007545766808046650887740294434681586137746131021055 := rfl
  have hBridge21 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0) = N3.frac (2767278534375631953282063278899315932073235142334951311995954017506781382305142501302898066512440867259597266234062623602285064427068) (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2767278534375631953282063278899315932073235142334951311995954017506781382305142501302898066512440867259597266234062623602285064427068 : Int) * (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) = (5534557068751263906564126557798631864146470284669902623991908035013562764610285002605796133024881734519194532468125247204570128854136 : Int) * 1 * 184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) = N3.frac (5534557068751263906564126557798631864146470284669902623991908035013562764610285002605796133024881734519194532468125247204570128854136) (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4177871052777808378998527463206789127351089386385690074650670256975384756658754744058142197249056148848587250686666030256530033489227512512300818610619383339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16749423803 : Int) * (487526758602892289769823088047050859520938857056359417352267948158996817229954381309089636493185464282015683421351042274641 : Int) * (4177871052777808378998527463206789127351089386385690074650670256975384756658754744058142197249056148848587250686666030256530033489227512512300818610619383339 : Int) = (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * 1116261051579 * 3742736564057329908942001995847985536991656408217293442314021358679087684108009762457979504281643179781174546771287433978518891470007112477103441 := rfl
  have hBridge31 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) = N3.frac (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723) (4177871052777808378998527463206789127351089386385690074650670256975384756658754744058142197249056148848587250686666030256530033489227512512300818610619383339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116261051579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16749423803 : Int) * (16749423803 : Int) * (1246038735272254898393241 : Int) = (280543197732502982809 : Int) * 1116261051579 * 1116261051579 := rfl
  have hBridge36 : (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) = N3.frac (280543197732502982809) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G039082P01LogY ^ 2) = (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogY) := pow_two q11EdgeS000G039082P01LogY
  have hBridge38 : (q11EdgeS000G039082P01LogY ^ 2) = N3.frac (280543197732502982809) (1246038735272254898393241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246038735272254898393241 - (280543197732502982809 : Int) * 1) * (1246038735272254898393241 : Int) = (1245758192074522395410432 : Int) * 1 * 1246038735272254898393241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2)) = N3.frac (1245758192074522395410432) (1246038735272254898393241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4177871052777808378998527463206789127351089386385690074650670256975384756658754744058142197249056148848587250686666030256530033489227512512300818610619383339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246038735272254898393241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4176930413236129723737136757576291820989513091176484193673973406939814990276370898789060154508301140499217191505505457330602758507443377542489185007569993728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245758192074522395410432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * 1246038735272254898393241 * (4176930413236129723737136757576291820989513091176484193673973406939814990276370898789060154508301140499217191505505457330602758507443377542489185007569993728 : Int) = (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * 4177871052777808378998527463206789127351089386385690074650670256975384756658754744058142197249056148848587250686666030256530033489227512512300818610619383339 * (1245758192074522395410432 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))) = N3.frac (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723) (4176930413236129723737136757576291820989513091176484193673973406939814990276370898789060154508301140499217191505505457330602758507443377542489185007569993728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4176930413236129723737136757576291820989513091176484193673973406939814990276370898789060154508301140499217191505505457330602758507443377542489185007569993728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * (2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 : Int) = (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * 1 * 4176930413236129723737136757576291820989513091176484193673973406939814990276370898789060154508301140499217191505505457330602758507443377542489185007569993728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2)))) = N3.frac (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723) (2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G039082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G039082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G039082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G039082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133010475383 : Int) * 549755813888 - (566505237691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G039082P01LogUp - q11EdgeS000G039082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133010475382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566505237691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133010475382 : Int) = (1 : Int) * 1099511627776 * (566505237691 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G039082P01LogUp - q11EdgeS000G039082P01LogDown) / q11EdgeS000G039082P01LogDown) = N3.frac (1) (1133010475382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (38288528787997855800923753611116008359070536669117771775344756230281637410866733238899718082992760454576157588800466692197191952984897627472817529236058275840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5534557068751263906564126557798631864146470284669902623991908035013562764610285002605796133024881734519194532468125247204570128854136 : Int) * 2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 - (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * 184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845) * (38288528787997855800923753611116008359070536669117771775344756230281637410866733238899718082992760454576157588800466692197191952984897627472817529236058275840 : Int) = (1149119967983473778709061361330979185319360544552932852187661152948574325362584003516402673697309905547405230585536410348804845802157639938599772844404329537 : Int) * 184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 * 2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) = N3.frac (1149119967983473778709061361330979185319360544552932852187661152948574325362584003516402673697309905547405230585536410348804845802157639938599772844404329537) (38288528787997855800923753611116008359070536669117771775344756230281637410866733238899718082992760454576157588800466692197191952984897627472817529236058275840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G039082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38288528787997855800923753611116008359070536669117771775344756230281637410866733238899718082992760454576157588800466692197191952984897627472817529236058275840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3651478651809487896053672181235886417300275484954621484312511084583438626372025798692676361369396253068557509307905835361212916658868563411027672694784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1149119967983473778709061361330979185319360544552932852187661152948574325362584003516402673697309905547405230585536410348804845802157639938599772844404329537 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 38288528787997855800923753611116008359070536669117771775344756230281637410866733238899718082992760454576157588800466692197191952984897627472817529236058275840) * (3651478651809487896053672181235886417300275484954621484312511084583438626372025798692676361369396253068557509307905835361212916658868563411027672694784000000000000000000000 : Int) = (5171612884746694676042297983857377435647444644329786894564635686958397613338386434020039163680609520891978393805316812554673005078813999315918903772369294003968091220602481 : Int) * 38288528787997855800923753611116008359070536669117771775344756230281637410866733238899718082992760454576157588800466692197191952984897627472817529236058275840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogK : Rat) * L2.lo)) = N3.frac (5171612884746694676042297983857377435647444644329786894564635686958397613338386434020039163680609520891978393805316812554673005078813999315918903772369294003968091220602481) (3651478651809487896053672181235886417300275484954621484312511084583438626372025798692676361369396253068557509307905835361212916658868563411027672694784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5534557068751263906564126557798631864146470284669902623991908035013562764610285002605796133024881734519194532468125247204570128854136 : Int) * 2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 + (8165792295142719142915848222034238450411622469287400937523288006928271319112638438902604257739578062738799792716889625893731228679723 : Int) * 184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845) * (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 : Int) = (3447359903950421336128082321145403255063802376963222322792528737317344590190879572229970130937032106870494978224960584633315805383671777674647628968367758141 : Int) * 184410726085953288885328272111354116378702770906482371722936592454635000603193913272120068758838074944708748670148165358501567289995845 * 2088465206618064861868568378788145910494756545588242096836986703469907495138185449394530077254150570249608595752752728665301379253721688771244592503784996864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) = N3.frac (3447359903950421336128082321145403255063802376963222322792528737317344590190879572229970130937032106870494978224960584633315805383671777674647628968367758141) (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133010475382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3447359903950421336128082321145403255063802376963222322792528737317344590190879572229970130937032106870494978224960584633315805383671777674647628968367758141 : Int) * 1133010475382 + (1 : Int) * 114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520) * (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 : Int) = (3447359904051802204937142604120907283600436591378775135841862761119012153413194796704550371660234160490268526109392083357587147679884814100282893256481053501 : Int) * 114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 * 1133010475382 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogUp - q11EdgeS000G039082P01LogDown) / q11EdgeS000G039082P01LogDown)) = N3.frac (3447359904051802204937142604120907283600436591378775135841862761119012153413194796704550371660234160490268526109392083357587147679884814100282893256481053501) (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G039082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10954435955428463688161016543707659251900826454863864452937533253750315879116077396078029084108188759205672527923717506083638749976605690233083018084352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3447359904051802204937142604120907283600436591378775135841862761119012153413194796704550371660234160490268526109392083357587147679884814100282893256481053501 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520) * (10954435955428463688161016543707659251900826454863864452937533253750315879116077396078029084108188759205672527923717506083638749976605690233083018084352000000000000000000000 : Int) = (15514838654249752461224703713845535175446657651955527430733063261502328670701491177244847274580027495636583827088819110515450819493473886379083265276112994722364641358132397 : Int) * 114865586363993567402771260833348025077211610007353315326034268690844912232600199716699154248978281363728472766401400076591575858954692882418452587708174827520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogUp - q11EdgeS000G039082P01LogDown) / q11EdgeS000G039082P01LogDown)) + ((q11EdgeS000G039082P01LogK : Rat) * L2.hi)) = N3.frac (15514838654249752461224703713845535175446657651955527430733063261502328670701491177244847274580027495636583827088819110515450819493473886379083265276112994722364641358132397) (10954435955428463688161016543707659251900826454863864452937533253750315879116077396078029084108188759205672527923717506083638749976605690233083018084352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3651478651809487896053672181235886417300275484954621484312511084583438626372025798692676361369396253068557509307905835361212916658868563411027672694784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557245445846 : Int) * 3651478651809487896053672181235886417300275484954621484312511084583438626372025798692676361369396253068557509307905835361212916658868563411027672694784000000000000000000000 ≤ (5171612884746694676042297983857377435647444644329786894564635686958397613338386434020039163680609520891978393805316812554673005078813999315918903772369294003968091220602481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956371347898805844462776491351444115113958589548052304093833321839589227298239966066194474194959047624725935711307951838478840463233637334599063835608581128288591734112256 rfl
  have hInt114 : (5171612884746694676042297983857377435647444644329786894564635686958397613338386434020039163680609520891978393805316812554673005078813999315918903772369294003968091220602481 : Int) * 1099511627776 < ((1557245445846 : Int)+1) * 3651478651809487896053672181235886417300275484954621484312511084583438626372025798692676361369396253068557509307905835361212916658868563411027672694784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695107303910682051590895689884442302186316895406569180218677762743849399073785832626481887174437205443831573596597883522734076195634926076428608859175418871711408265887743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogK : Rat) * L2.lo))) = N3.frac (1557245445846) 1099511627776 := root129_rdn_cert (1557245445846 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10954435955428463688161016543707659251900826454863864452937533253750315879116077396078029084108188759205672527923717506083638749976605690233083018084352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557245445848 : Int)-1) * 10954435955428463688161016543707659251900826454863864452937533253750315879116077396078029084108188759205672527923717506083638749976605690233083018084352000000000000000000000 < (15514838654249752461224703713845535175446657651955527430733063261502328670701491177244847274580027495636583827088819110515450819493473886379083265276112994722364641358132397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2545232701684119782840095230163327827977013221845755020409715946351143161695347498913791793345779740254198565564808860337535714880177756249122823207100011506603200790659071 rfl
  have hInt118 : (15514838654249752461224703713845535175446657651955527430733063261502328670701491177244847274580027495636583827088819110515450819493473886379083265276112994722364641358132397 : Int) * 1099511627776 ≤ (1557245445848 : Int) * 10954435955428463688161016543707659251900826454863864452937533253750315879116077396078029084108188759205672527923717506083638749976605690233083018084352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8409203253744343905320921313544331423923813233018109432527817307399172717420729897164237290762409018951473962358908645746103035096427933983960194877251988493396799209340928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogUp - q11EdgeS000G039082P01LogDown) / q11EdgeS000G039082P01LogDown)) + ((q11EdgeS000G039082P01LogK : Rat) * L2.hi))) = N3.frac (1557245445848) 1099511627776 := root129_rup_cert (1557245445848 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G039082P01LogPositive.lo = N3.frac (778622722923) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G039082P01LogPositive.hi = N3.frac (194655680731) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557245445846 : Int) * 549755813888 = (778622722923 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogK : Rat) * L2.lo))) = q11EdgeS000G039082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557245445848 : Int) * 137438953472 = (194655680731 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G039082P01LogY * q11EdgeS000G039082P01LogP6) / ((1 : Rat) - (q11EdgeS000G039082P01LogY ^ 2))))) + ((q11EdgeS000G039082P01LogUp - q11EdgeS000G039082P01LogDown) / q11EdgeS000G039082P01LogDown)) + ((q11EdgeS000G039082P01LogK : Rat) * L2.hi))) = q11EdgeS000G039082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G039082P01LogValue : QI := ⟨((778622722923 : Rat) / 549755813888), ((194655680731 : Rat) / 137438953472)⟩
theorem q11EdgeS000G039082P01LogValue_exact : logI q11EdgeS000G039082P01LogArgument = q11EdgeS000G039082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P01LogArgument q11EdgeS000G039082P01LogK q11EdgeS000G039082P01LogPositive q11EdgeS000G039082P01LogValue q11EdgeS000G039082P01LogK_exact q11EdgeS000G039082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01LogArgument = N3.frac (25809017253711213221634762649765040905082369) (6261485482370436659412845626012710006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6261485482370436659412845626012710006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6261485482370436659412845626012710006249999 rfl
  have hInt7 : (0 : Int) * 6261485482370436659412845626012710006250000 < (25809017253711213221634762649765040905082369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25809017253711213221634762649765040905082368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P01LogPositive.lo = N3.frac (778622722923) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G039082P01LogPositive.hi = N3.frac (194655680731) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G039082P01LogValue.lo = N3.frac (778622722923) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G039082P01LogValue.hi = N3.frac (194655680731) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778622722923 : Int) * 549755813888 = (778622722923 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G039082P01LogPositive.lo = q11EdgeS000G039082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194655680731 : Int) * 137438953472 = (194655680731 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G039082P01LogPositive.hi = q11EdgeS000G039082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P01AtanMagnitude : Rat := ((5077294118682666718463 : Rat) / 173498374925000000000)
def q11EdgeS000G039082P01AtanReduced : Rat := ((173498374925000000000 : Rat) / 5077294118682666718463)
def q11EdgeS000G039082P01AtanRatio : Rat := ((173498374925000000000 : Rat) / 5077294118682666718463)
def q11EdgeS000G039082P01AtanDown : Rat := ((18785939535 : Rat) / 549755813888)
def q11EdgeS000G039082P01AtanUp : Rat := ((37571879071 : Rat) / 1099511627776)
def q11EdgeS000G039082P01AtanIndex : Nat := 0
theorem q11EdgeS000G039082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P01AtanArgument = q11EdgeS000G039082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P01AtanArgument = N3.frac (5077294118682666718463) (173498374925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt5 : (0 : Int) * 173498374925000000000 ≤ (5077294118682666718463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077294118682666718463 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P01AtanMagnitude = N3.frac (5077294118682666718463) (173498374925000000000) := rfl
  have hInt8 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077294118682666718463 : Int) * 173498374925000000000 = (5077294118682666718463 : Int) * 173498374925000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P01AtanArgument = q11EdgeS000G039082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P01AtanMagnitude = q11EdgeS000G039082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P01AtanMagnitude = N3.frac (5077294118682666718463) (173498374925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt5 : (1 : Int) * 173498374925000000000 < (5077294118682666718463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4903795743757666718462 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (173498374925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 173498374925000000000 * (5077294118682666718463 : Int) = (173498374925000000000 : Int) * 1 * (5077294118682666718463 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P01AtanMagnitude) = N3.frac (173498374925000000000) (5077294118682666718463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P01AtanReduced = N3.frac (173498374925000000000) (5077294118682666718463) := rfl
  have hInt14 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (173498374925000000000 : Int) * 5077294118682666718463 = (173498374925000000000 : Int) * 5077294118682666718463 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P01AtanMagnitude) = q11EdgeS000G039082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P01AtanIndex_exact : atIdx q11EdgeS000G039082P01AtanReduced = q11EdgeS000G039082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P01AtanReduced = N3.frac (173498374925000000000) (5077294118682666718463) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5077294118682666718463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077294118682666718462 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (173498374925000000000 : Int) * 8 < (1 : Int) * 5077294118682666718463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3689307119282666718462 rfl
  have hBridge13 : q11EdgeS000G039082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P01AtanIndex]
theorem q11EdgeS000G039082P01AtanRatio_exact : (q11EdgeS000G039082P01AtanReduced - (q11EdgeS000G039082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P01AtanReduced * ((q11EdgeS000G039082P01AtanIndex : Rat) / 4)) = q11EdgeS000G039082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P01AtanReduced = N3.frac (173498374925000000000) (5077294118682666718463) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((173498374925000000000 : Int) * 1 - (0 : Int) * 5077294118682666718463) * (5077294118682666718463 : Int) = (173498374925000000000 : Int) * 5077294118682666718463 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P01AtanReduced - ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (173498374925000000000) (5077294118682666718463) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173498374925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077294118682666718463 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P01AtanReduced * ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P01AtanReduced * ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (173498374925000000000 : Int) * 1 * (5077294118682666718463 : Int) = (173498374925000000000 : Int) * 5077294118682666718463 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P01AtanReduced - ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P01AtanReduced * ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (173498374925000000000) (5077294118682666718463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P01AtanRatio = N3.frac (173498374925000000000) (5077294118682666718463) := rfl
  have hInt35 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5077294118682666718463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (173498374925000000000 : Int) * 5077294118682666718463 = (173498374925000000000 : Int) * 5077294118682666718463 := rfl
  have hBridge38 : ((q11EdgeS000G039082P01AtanReduced - ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P01AtanReduced * ((q11EdgeS000G039082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P01AtanDown_exact : rdn q11EdgeS000G039082P01AtanRatio = q11EdgeS000G039082P01AtanDown := by
  have hBridge1 : q11EdgeS000G039082P01AtanRatio = N3.frac (173498374925000000000) (5077294118682666718463) := rfl
  have hInt2 : 0 < (5077294118682666718463 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37571879070 : Int) * 5077294118682666718463 ≤ (173498374925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310110265594427730590 rfl
  have hInt4 : (173498374925000000000 : Int) * 1099511627776 < ((37571879070 : Int)+1) * 5077294118682666718463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4767183853088238987872 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P01AtanRatio) = N3.frac (37571879070) 1099511627776 := root129_rdn_cert (37571879070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37571879070 : Int) * 549755813888 = (18785939535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P01AtanRatio) = q11EdgeS000G039082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P01AtanUp_exact : rup q11EdgeS000G039082P01AtanRatio = q11EdgeS000G039082P01AtanUp := by
  have hBridge1 : q11EdgeS000G039082P01AtanRatio = N3.frac (173498374925000000000) (5077294118682666718463) := rfl
  have hInt2 : 0 < (5077294118682666718463 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37571879071 : Int)-1) * 5077294118682666718463 < (173498374925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310110265594427730589 rfl
  have hInt4 : (173498374925000000000 : Int) * 1099511627776 ≤ (37571879071 : Int) * 5077294118682666718463 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4767183853088238987873 rfl
  have hBridge5 : (rup q11EdgeS000G039082P01AtanRatio) = N3.frac (37571879071) 1099511627776 := root129_rup_cert (37571879071 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P01AtanUp = N3.frac (37571879071) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37571879071 : Int) * 1099511627776 = (37571879071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P01AtanRatio) = q11EdgeS000G039082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P01AtanH0 : Rat := ((17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043 : Rat) / (7 * 2 ^ 390))
def q11EdgeS000G039082P01AtanH1 : Rat := ((58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367 : Rat) / (21 * 2 ^ 312))
def q11EdgeS000G039082P01AtanH2 : Rat := ((193087862464611858234998456213645376850083824310095671250683883462656663 : Rat) / (35 * 2 ^ 234))
def q11EdgeS000G039082P01AtanH3 : Rat := ((91260973062972413581744009710005288284560919861 : Rat) / (7 * 2 ^ 156))
def q11EdgeS000G039082P01AtanH4 : Rat := ((301942709111119649663269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G039082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P01AtanP1 : Rat := ((352911524212676016225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G039082P01AtanP2 : Rat := ((124546543922114210053658041677336463250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G039082P01AtanP3 : Rat := ((43953910650974325968039818136879163298918998575574038741390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G039082P01AtanP4 : Rat := ((15511841602943124077012523573006141317191333544484984653078743500115271141562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G039082P01AtanP5 : Rat := ((5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G039082P01AtanP6 : Rat := ((1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G039082P01AtanH6_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 6 0 = q11EdgeS000G039082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P01AtanH5_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 5 1 = q11EdgeS000G039082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-352911524212676016225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH6)) = q11EdgeS000G039082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P01AtanDown ^ 2) 5 0 q11EdgeS000G039082P01AtanH6 q11EdgeS000G039082P01AtanH5 q11EdgeS000G039082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10a190f4e7440965 : q11EdgeS000G039082P01AtanH4 = N3.frac (301942709111119649663269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanH4_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 4 2 = q11EdgeS000G039082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH4 = N3.frac (301942709111119649663269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_10a190f4e7440965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-352911524212676016225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-32082865837516001475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH5) = N3.frac (-32082865837516001475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-32082865837516001475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301942709111119649663269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH5)) = N3.frac (301942709111119649663269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301942709111119649663269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301942709111119649663269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH5)) = q11EdgeS000G039082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P01AtanDown ^ 2) 4 1 q11EdgeS000G039082P01AtanH5 q11EdgeS000G039082P01AtanH4 q11EdgeS000G039082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49681400e94aae28 : q11EdgeS000G039082P01AtanH3 = N3.frac (91260973062972413581744009710005288284560919861) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanH3_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 3 3 = q11EdgeS000G039082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH3 = N3.frac (91260973062972413581744009710005288284560919861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49681400e94aae28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P01AtanH4 = N3.frac (301942709111119649663269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_10a190f4e7440965
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-352911524212676016225 : Int) * (301942709111119649663269 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-11839895744145543712327476394628634847837725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH4) = N3.frac (-11839895744145543712327476394628634847837725) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-11839895744145543712327476394628634847837725 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91260973062972413581744009710005288284560919861 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH4)) = N3.frac (91260973062972413581744009710005288284560919861) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91260973062972413581744009710005288284560919861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91260973062972413581744009710005288284560919861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH4)) = q11EdgeS000G039082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P01AtanDown ^ 2) 3 2 q11EdgeS000G039082P01AtanH4 q11EdgeS000G039082P01AtanH3 q11EdgeS000G039082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_055afe3059e6ec30 : q11EdgeS000G039082P01AtanH2 = N3.frac (193087862464611858234998456213645376850083824310095671250683883462656663) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanH2_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 2 4 = q11EdgeS000G039082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH2 = N3.frac (193087862464611858234998456213645376850083824310095671250683883462656663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_055afe3059e6ec30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P01AtanH3 = N3.frac (91260973062972413581744009710005288284560919861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49681400e94aae28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-352911524212676016225 : Int) * (91260973062972413581744009710005288284560919861 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-32207049104785562634941586022267163709445382135030458773358960744725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH3) = N3.frac (-32207049104785562634941586022267163709445382135030458773358960744725) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-32207049104785562634941586022267163709445382135030458773358960744725 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193087862464611858234998456213645376850083824310095671250683883462656663 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH3)) = N3.frac (193087862464611858234998456213645376850083824310095671250683883462656663) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193087862464611858234998456213645376850083824310095671250683883462656663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193087862464611858234998456213645376850083824310095671250683883462656663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH3)) = q11EdgeS000G039082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P01AtanDown ^ 2) 2 3 q11EdgeS000G039082P01AtanH3 q11EdgeS000G039082P01AtanH2 q11EdgeS000G039082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_78cd8fdfbe40fda2 : q11EdgeS000G039082P01AtanH1 = N3.frac (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367) (((21 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanH1_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 1 5 = q11EdgeS000G039082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH1 = N3.frac (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78cd8fdfbe40fda2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P01AtanH2 = N3.frac (193087862464611858234998456213645376850083824310095671250683883462656663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_055afe3059e6ec30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-352911524212676016225 : Int) * (193087862464611858234998456213645376850083824310095671250683883462656663 : Int) * (((7 * 2 ^ 312 : Nat) : Int) : Int) = (-13628586369870744865711923074063758215252119639677755747693158353051454333946877928358471435 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH2) = N3.frac (-13628586369870744865711923074063758215252119639677755747693158353051454333946877928358471435) (((7 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 312 : Nat) : Int) + (-13628586369870744865711923074063758215252119639677755747693158353051454333946877928358471435 : Int) * 3) * (((21 * 2 ^ 312 : Nat) : Int) : Int) = (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367 : Int) * 3 * ((7 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH2)) = N3.frac (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367) (((21 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367 : Int) * ((21 * 2 ^ 312 : Nat) : Int) = (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367 : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH2)) = q11EdgeS000G039082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P01AtanDown ^ 2) 1 4 q11EdgeS000G039082P01AtanH2 q11EdgeS000G039082P01AtanH1 q11EdgeS000G039082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c015c2cfa64ef0b : q11EdgeS000G039082P01AtanH0 = N3.frac (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043) (((7 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanH0_exact : hsum (-q11EdgeS000G039082P01AtanDown ^ 2) 0 6 = q11EdgeS000G039082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge8 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (-352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P01AtanH0 = N3.frac (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5c015c2cfa64ef0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P01AtanH1 = N3.frac (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78cd8fdfbe40fda2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-352911524212676016225 : Int) * (58365009754352772830891739008851499359021945424270690910996339488829666263812549405905294150367 : Int) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (-6865894851032113484954937157193500931714141601806374827705308165467758675205139723249088282027743859614949893901525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH1) = N3.frac (-6865894851032113484954937157193500931714141601806374827705308165467758675205139723249088282027743859614949893901525) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 390 : Nat) : Int) + (-6865894851032113484954937157193500931714141601806374827705308165467758675205139723249088282027743859614949893901525 : Int) * 1) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043 : Int) * 1 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH1)) = N3.frac (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) = (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P01AtanDown ^ 2)) * q11EdgeS000G039082P01AtanH1)) = q11EdgeS000G039082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P01AtanDown ^ 2) 0 5 q11EdgeS000G039082P01AtanH1 q11EdgeS000G039082P01AtanH0 q11EdgeS000G039082P01AtanH1_exact hBridge33
theorem q11EdgeS000G039082P01AtanP0_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f6169da0b853e41 : q11EdgeS000G039082P01AtanP1 = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanP1_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP1 = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f6169da0b853e41
  have hBridge2 : q11EdgeS000G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge10 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (352911524212676016225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01AtanP0 * (q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352911524212676016225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (352911524212676016225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P01AtanP0 * (q11EdgeS000G039082P01AtanDown ^ 2)) = q11EdgeS000G039082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01AtanDown ^ 2) 0 q11EdgeS000G039082P01AtanP0 q11EdgeS000G039082P01AtanP1 q11EdgeS000G039082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94a5bbfefa1ad8f9 : q11EdgeS000G039082P01AtanP2 = N3.frac (124546543922114210053658041677336463250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanP2_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP2 = N3.frac (124546543922114210053658041677336463250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94a5bbfefa1ad8f9
  have hBridge2 : q11EdgeS000G039082P01AtanP1 = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f6169da0b853e41
  have hBridge3 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge10 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352911524212676016225 : Int) * (352911524212676016225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (124546543922114210053658041677336463250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01AtanP1 * (q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (124546543922114210053658041677336463250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124546543922114210053658041677336463250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (124546543922114210053658041677336463250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P01AtanP1 * (q11EdgeS000G039082P01AtanDown ^ 2)) = q11EdgeS000G039082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01AtanDown ^ 2) 1 q11EdgeS000G039082P01AtanP1 q11EdgeS000G039082P01AtanP2 q11EdgeS000G039082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6814d2f6baeafe3a : q11EdgeS000G039082P01AtanP3 = N3.frac (43953910650974325968039818136879163298918998575574038741390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanP3_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP3 = N3.frac (43953910650974325968039818136879163298918998575574038741390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6814d2f6baeafe3a
  have hBridge2 : q11EdgeS000G039082P01AtanP2 = N3.frac (124546543922114210053658041677336463250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94a5bbfefa1ad8f9
  have hBridge3 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge10 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124546543922114210053658041677336463250625 : Int) * (352911524212676016225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (43953910650974325968039818136879163298918998575574038741390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01AtanP2 * (q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (43953910650974325968039818136879163298918998575574038741390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43953910650974325968039818136879163298918998575574038741390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (43953910650974325968039818136879163298918998575574038741390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P01AtanP2 * (q11EdgeS000G039082P01AtanDown ^ 2)) = q11EdgeS000G039082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01AtanDown ^ 2) 2 q11EdgeS000G039082P01AtanP2 q11EdgeS000G039082P01AtanP3 q11EdgeS000G039082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78fae61126d59083 : q11EdgeS000G039082P01AtanP4 = N3.frac (15511841602943124077012523573006141317191333544484984653078743500115271141562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanP4_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP4 = N3.frac (15511841602943124077012523573006141317191333544484984653078743500115271141562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78fae61126d59083
  have hBridge2 : q11EdgeS000G039082P01AtanP3 = N3.frac (43953910650974325968039818136879163298918998575574038741390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6814d2f6baeafe3a
  have hBridge3 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge10 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43953910650974325968039818136879163298918998575574038741390625 : Int) * (352911524212676016225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15511841602943124077012523573006141317191333544484984653078743500115271141562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01AtanP3 * (q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (15511841602943124077012523573006141317191333544484984653078743500115271141562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15511841602943124077012523573006141317191333544484984653078743500115271141562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15511841602943124077012523573006141317191333544484984653078743500115271141562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P01AtanP3 * (q11EdgeS000G039082P01AtanDown ^ 2)) = q11EdgeS000G039082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01AtanDown ^ 2) 3 q11EdgeS000G039082P01AtanP3 q11EdgeS000G039082P01AtanP4 q11EdgeS000G039082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_175d74c8de441ffd : q11EdgeS000G039082P01AtanP5 = N3.frac (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanP5_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP5 = N3.frac (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_175d74c8de441ffd
  have hBridge2 : q11EdgeS000G039082P01AtanP4 = N3.frac (15511841602943124077012523573006141317191333544484984653078743500115271141562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_78fae61126d59083
  have hBridge3 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge10 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15511841602943124077012523573006141317191333544484984653078743500115271141562890625 : Int) * (352911524212676016225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01AtanP4 * (q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P01AtanP4 * (q11EdgeS000G039082P01AtanDown ^ 2)) = q11EdgeS000G039082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01AtanDown ^ 2) 4 q11EdgeS000G039082P01AtanP4 q11EdgeS000G039082P01AtanP5 q11EdgeS000G039082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6285d90cd6e25719 : q11EdgeS000G039082P01AtanP6 = N3.frac (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanP6_exact : (q11EdgeS000G039082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P01AtanP6 = N3.frac (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6285d90cd6e25719
  have hBridge2 : q11EdgeS000G039082P01AtanP5 = N3.frac (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_175d74c8de441ffd
  have hBridge3 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18785939535 : Int) * (18785939535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (352911524212676016225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P01AtanDown ^ 2) = (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanDown) := pow_two q11EdgeS000G039082P01AtanDown
  have hBridge10 : (q11EdgeS000G039082P01AtanDown ^ 2) = N3.frac (352911524212676016225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5474307663440257479766744925190426206550210003576144653370906015977825363075308166987366098420400390625 : Int) * (352911524212676016225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P01AtanP5 * (q11EdgeS000G039082P01AtanDown ^ 2)) = N3.frac (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P01AtanP5 * (q11EdgeS000G039082P01AtanDown ^ 2)) = q11EdgeS000G039082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P01AtanDown ^ 2) 5 q11EdgeS000G039082P01AtanP5 q11EdgeS000G039082P01AtanP6 q11EdgeS000G039082P01AtanP5_exact hBridge19
def q11EdgeS000G039082P01AtanSeries : QI := ⟨((1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Rat) / (91 * 2 ^ 507)), ((1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS000G039082P01AtanShifted : QI := ⟨((1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Rat) / (91 * 2 ^ 507)), ((1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Rat) / (91 * 2 ^ 507))⟩
def q11EdgeS000G039082P01AtanPositive : QI := ⟨((5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS000G039082P01AtanValue : QI := ⟨((844775780463 : Rat) / 549755813888), ((52798486279 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_371fa6ad4cf1225f : q11EdgeS000G039082P01AtanSeries.lo = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9099d962c2ea7ee : q11EdgeS000G039082P01AtanSeries.hi = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanSeries_exact : atser q11EdgeS000G039082P01AtanRatio = q11EdgeS000G039082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P01AtanRatio q11EdgeS000G039082P01AtanDown q11EdgeS000G039082P01AtanUp q11EdgeS000G039082P01AtanH0 q11EdgeS000G039082P01AtanP6 q11EdgeS000G039082P01AtanSeries
    q11EdgeS000G039082P01AtanDown_exact q11EdgeS000G039082P01AtanUp_exact q11EdgeS000G039082P01AtanH0_exact q11EdgeS000G039082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01AtanDown = N3.frac (18785939535) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P01AtanUp = N3.frac (37571879071) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P01AtanH0 = N3.frac (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5c015c2cfa64ef0b
  have hBridge7 : q11EdgeS000G039082P01AtanP6 = N3.frac (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6285d90cd6e25719
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18785939535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18785939535 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (18785939535 : Int) * (17645232881133694573616055027707145483744009051566713732413130136936615594955545214190342193906414463221754389763552043 : Int) * (((7 * 2 ^ 429 : Nat) : Int) : Int) = (331482277985971428511108816055739184745063279461224981195767232392577530694372923406738392435685147554733359262718911626623720005 : Int) * 549755813888 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanH0) = N3.frac (331482277985971428511108816055739184745063279461224981195767232392577530694372923406738392435685147554733359262718911626623720005) (((7 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18785939535 : Int) * (1931946261513834295587343155153269155688408890001040323663295627682760507885810428138778614158557576263336082847558837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) = N3.frac (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) / (13 : Rat)) = N3.frac (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : ((331482277985971428511108816055739184745063279461224981195767232392577530694372923406738392435685147554733359262718911626623720005 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanH0) - ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) / (13 : Rat))) = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt37 : ((331482277985971428511108816055739184745063279461224981195767232392577530694372923406738392435685147554733359262718911626623720005 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36293425653668188642913145824005438016342950707916009607435501360478211063028725387487557634333757530499182889757990950968148193359375 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1302396824956223290936861255187981780141757797779247041122715747790804825556557691868357238022381538815731172371036223278639629355259392825576975750330985 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanH0) + ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) / (13 : Rat))) = N3.frac (1302396824956223290936861255187981780141757797779247041122715747790804825556557691868357238022381538815731172371036223278639629355259392825576975750330985) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37571879071 : Int) * 549755813888 - (18785939535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G039082P01AtanUp - q11EdgeS000G039082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt47 : ((1302396824956223290936861255187981780141757797779247041122715747790804825556557691868357238022381538815731172371036223278639629355259392825576975750330985 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 507 : Nat) : Int)) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * ((91 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanH0) + ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P01AtanUp - q11EdgeS000G039082P01AtanDown)) = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P01AtanSeries.lo = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_371fa6ad4cf1225f
  have hBridge52 : q11EdgeS000G039082P01AtanSeries.hi = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9099d962c2ea7ee
  have hInt53 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt54 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanH0) - ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) / (13 : Rat))) = q11EdgeS000G039082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt58 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanH0) + ((q11EdgeS000G039082P01AtanDown * q11EdgeS000G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P01AtanUp - q11EdgeS000G039082P01AtanDown)) = q11EdgeS000G039082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48012e5a4f635446 : q11EdgeS000G039082P01AtanShifted.lo = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d60fc3ec1bb48fd : q11EdgeS000G039082P01AtanShifted.hi = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanShifted_exact : atanS q11EdgeS000G039082P01AtanReduced = q11EdgeS000G039082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P01AtanReduced q11EdgeS000G039082P01AtanRatio q11EdgeS000G039082P01AtanIndex q11EdgeS000G039082P01AtanSeries q11EdgeS000G039082P01AtanShifted
    q11EdgeS000G039082P01AtanIndex_exact q11EdgeS000G039082P01AtanRatio_exact q11EdgeS000G039082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01AtanSeries.lo = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_371fa6ad4cf1225f
  have hBridge5 : q11EdgeS000G039082P01AtanSeries.hi = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9099d962c2ea7ee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt8 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt9 : ((0 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * 1) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * 1 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P01AtanSeries.lo) = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt13 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt14 : ((0 : Int) * ((91 * 2 ^ 507 : Nat) : Int) + (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * 1) * (((91 * 2 ^ 507 : Nat) : Int) : Int) = (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * 1 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P01AtanSeries.hi) = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P01AtanShifted.lo = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48012e5a4f635446
  have hBridge17 : q11EdgeS000G039082P01AtanShifted.hi = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d60fc3ec1bb48fd
  have hInt18 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt19 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt20 : (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P01AtanSeries.lo) = q11EdgeS000G039082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt23 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt24 : (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * ((91 * 2 ^ 507 : Nat) : Int) = (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P01AtanSeries.hi) = q11EdgeS000G039082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a28e2caf0c20fc52 : q11EdgeS000G039082P01AtanPositive.lo = N3.frac (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06c2c5ff1d77c216 : q11EdgeS000G039082P01AtanPositive.hi = N3.frac (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P01AtanPositive_exact : atanP q11EdgeS000G039082P01AtanMagnitude = q11EdgeS000G039082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P01AtanMagnitude q11EdgeS000G039082P01AtanReduced q11EdgeS000G039082P01AtanShifted q11EdgeS000G039082P01AtanPositive
    q11EdgeS000G039082P01AtanReduced_exact q11EdgeS000G039082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01AtanMagnitude = N3.frac (5077294118682666718463) (173498374925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt7 : (1 : Int) * 173498374925000000000 < (5077294118682666718463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4903795743757666718462 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P01AtanShifted.lo = N3.frac (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48012e5a4f635446
  have hBridge24 : q11EdgeS000G039082P01AtanShifted.hi = N3.frac (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433) (((91 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d60fc3ec1bb48fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((91 * 2 ^ 507 : Nat) : Int) - (1302396824990900917655459313422323253275446534818202415998510715408991261509427421877219380531042165693023380546761839823079082807833338844475319739939433 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679 : Int) * 100000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P01AtanShifted.hi) = N3.frac (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((91 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((91 * 2 ^ 507 : Nat) : Int) - (1302396824956223290428753296036627139140973756243170908893914437879980691052460672821662283139979383390905365490363617851651068898647519512022901043299735 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953 : Int) * 200000000000000000000 * ((91 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P01AtanShifted.lo) = N3.frac (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P01AtanPositive.lo = N3.frac (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a28e2caf0c20fc52
  have hBridge46 : q11EdgeS000G039082P01AtanPositive.hi = N3.frac (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06c2c5ff1d77c216
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P01AtanShifted.hi) = q11EdgeS000G039082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P01AtanShifted.lo) = q11EdgeS000G039082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P01AtanValue_exact : atanI q11EdgeS000G039082P01AtanArgument = q11EdgeS000G039082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P01AtanArgument q11EdgeS000G039082P01AtanMagnitude q11EdgeS000G039082P01AtanPositive q11EdgeS000G039082P01AtanValue
    q11EdgeS000G039082P01AtanMagnitude_exact q11EdgeS000G039082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01AtanArgument = N3.frac (5077294118682666718463) (173498374925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (173498374925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173498374924999999999 rfl
  have hInt7 : (0 : Int) * 173498374925000000000 ≤ (5077294118682666718463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077294118682666718463 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P01AtanPositive.lo = N3.frac (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a28e2caf0c20fc52
  have hBridge10 : q11EdgeS000G039082P01AtanPositive.hi = N3.frac (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06c2c5ff1d77c216
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1689551560926 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1857008445246668337402445176104705910960584811721861717375902104746423256687177470876738870460262243299050912272559889609231351886736850120433455987030159012133972475904 rfl
  have hInt13 : (5587543330348417516405114739066164424106006037991043206065996454029564767492516169212763626347742165052028571987461292408002843721674828460592702395768042124865887816679 : Int) * 1099511627776 < ((1689551560926 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1779204266161399413710839277158374201975382304854296679144843921825209744690085523439393678388093204707915497097654544739386450184498144604333341017769840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P01AtanPositive.lo) = N3.frac (1689551560926) 1099511627776 := root129_rdn_cert (1689551560926 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1689551560928 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1857008518515940261211865070335813751658858503205213545498440223079904434226200122007685546915370444476022367187442425316448777654163823175608322769245729395861018902527 rfl
  have hInt17 : (5587543330351724632667297765035628479800971490806887825981929444131432315843467710954466271620347205447624090598745441585925631806923290934274079016811444156900366332953 : Int) * 1099511627776 ≤ (1689551560928 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1779204192892127489901419382927266361277108613370944851022305803491728567151062872308447001932985003530944042182772009032169024417071171549158474235554270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS000G039082P01AtanPositive.hi) = N3.frac (1689551560928) 1099511627776 := root129_rup_cert (1689551560928 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P01AtanValue.lo = N3.frac (844775780463) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G039082P01AtanValue.hi = N3.frac (52798486279) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689551560926 : Int) * 549755813888 = (844775780463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P01AtanPositive.lo) = q11EdgeS000G039082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689551560928 : Int) * 34359738368 = (52798486279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P01AtanPositive.hi) = q11EdgeS000G039082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P01 : EV := ⟨⟨((-16686086457 : Rat) / 34359738368), ((-133488691655 : Rat) / 274877906944)⟩, ⟨((778622722923 : Rat) / 1099511627776), ((194655680731 : Rat) / 274877906944)⟩, ⟨((844775780463 : Rat) / 549755813888), ((52798486279 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G039082P01AtU_exact : edge q11EdgeS000G039082P01U q11EdgeS000G039082Y = q11EdgeS000G039082P01 := by
  refine q11Edge082_exact q11EdgeS000G039082P01U q11EdgeS000G039082Y q11EdgeS000G039082P01LogArgument q11EdgeS000G039082P01AtanArgument q11EdgeS000G039082P01LogValue q11EdgeS000G039082P01AtanValue q11EdgeS000G039082P01
    q11EdgeS000G039082P01LogArgument_exact q11EdgeS000G039082P01AtanArgument_exact q11EdgeS000G039082P01LogValue_exact q11EdgeS000G039082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P01U = N3.frac (5077294118682666718463) (2502296042112211122500) := rfl
  have hBridge5 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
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
  have hInt17 : 0 < (2502296042112211122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2502296042112211122499 rfl
  have hInt18 : (0 : Int) * 2502296042112211122500 ≤ (5077294118682666718463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077294118682666718463 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P01LogValue.lo = N3.frac (778622722923) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G039082P01LogValue.hi = N3.frac (194655680731) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778622722923 : Int) * (1099511627776 : Int) = (778622722923 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) = N3.frac (778622722923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194655680731 : Int) * (274877906944 : Int) = (194655680731 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) = N3.frac (194655680731) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P01AtanValue.lo = N3.frac (844775780463) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G039082P01AtanValue.hi = N3.frac (52798486279) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778622722923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320888904853 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320888904853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5077294118682666718463 : Int) * (-320888904853 : Int) * (2751303594440239496546547138560000 : Int) = (-1629247349360658730321183345400939 : Int) * 2502296042112211122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1629247349360658730321183345400939) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (844775780463 : Int) * (4298911866312874213353979904 : Int) = (458022578394778325282109375 : Int) * 1000918416844884449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.lo) = N3.frac (458022578394778325282109375) (4298911866312874213353979904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298911866312874213353979904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1629247349360658730321183345400939 : Int) * 4298911866312874213353979904 + (458022578394778325282109375 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (-1336112899188000602140633345400939 : Int) * 2751303594440239496546547138560000 * 4298911866312874213353979904 := rfl
  have hBridge57 : ((q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.lo)) = N3.frac (-1336112899188000602140633345400939) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194655680731 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80222226213 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80222226213) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2502296042112211122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687825898610059874136636784640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5077294118682666718463 : Int) * (-80222226213 : Int) * (687825898610059874136636784640000 : Int) = (-407311837338895359050625169670619 : Int) * 2502296042112211122500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) - (1 : Rat))) = N3.frac (-407311837338895359050625169670619) (687825898610059874136636784640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268681991644554638334623744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (52798486279 : Int) * (268681991644554638334623744 : Int) = (28626411149707531731484375 : Int) * 1000918416844884449 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.hi) = N3.frac (28626411149707531731484375) (268681991644554638334623744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687825898610059874136636784640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268681991644554638334623744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687825898610059874136636784640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407311837338895359050625169670619 : Int) * 268681991644554638334623744 + (28626411149707531731484375 : Int) * 687825898610059874136636784640000) * (687825898610059874136636784640000 : Int) = (-334028224795644077818025169670619 : Int) * 687825898610059874136636784640000 * 268681991644554638334623744 := rfl
  have hBridge77 : ((q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.hi)) = N3.frac (-334028224795644077818025169670619) (687825898610059874136636784640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-533954766624 : Int) * 2751303594440239496546547138560000 ≤ (-1336112899188000602140633345400939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2401293586662911649448908172558336 rfl
  have hInt80 : (-1336112899188000602140633345400939 : Int) * 1099511627776 < ((-533954766624 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350010007777327847097638966001663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.lo))) = N3.frac (-533954766624) 1099511627776 := root129_rdn_cert (-533954766624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687825898610059874136636784640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-533954766620 : Int)-1) * 687825898610059874136636784640000 < (-334028224795644077818025169670619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27863421433259590014155049926655 rfl
  have hInt84 : (-334028224795644077818025169670619 : Int) * 1099511627776 ≤ (-533954766620 : Int) * 687825898610059874136636784640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659962477176800284122481734713344 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.hi))) = N3.frac (-533954766620) 1099511627776 := root129_rup_cert (-533954766620 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P01.g.lo = N3.frac (-16686086457) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-533954766624 : Int) * 34359738368 = (-16686086457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.lo))) = q11EdgeS000G039082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P01.g.hi = N3.frac (-133488691655) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-533954766620 : Int) * 274877906944 = (-133488691655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P01AtanValue.hi))) = q11EdgeS000G039082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P01.l.lo = N3.frac (778622722923) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778622722923 : Int) * 1099511627776 = (778622722923 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.lo) = q11EdgeS000G039082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P01.l.hi = N3.frac (194655680731) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194655680731 : Int) * 274877906944 = (194655680731 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P01LogValue.hi) = q11EdgeS000G039082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P01.a.lo = N3.frac (844775780463) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844775780463 : Int) * 549755813888 = (844775780463 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G039082P01AtanValue.lo = q11EdgeS000G039082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P01.a.hi = N3.frac (52798486279) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52798486279 : Int) * 34359738368 = (52798486279 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G039082P01AtanValue.hi = q11EdgeS000G039082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P01_exact : edge (q11EdgeS000G039082X - pinnedEdge 1) q11EdgeS000G039082Y = q11EdgeS000G039082P01 := by
  rw [q11EdgeS000G039082P01U_exact]
  exact q11EdgeS000G039082P01AtU_exact

end Li2Lean.P0.Q11Data
end
