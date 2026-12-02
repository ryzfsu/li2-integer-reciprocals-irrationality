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
def q11EdgeS000G039082P02U : Rat := ((9529014226837280656301 : Rat) / 5004592084224422245000)
def q11EdgeS000G039082P02LogArgument : Rat := ((90922518879673761121817229973467833291002601 : Rat) / 25045941929481746637651382504050840025000000)
def q11EdgeS000G039082P02AtanArgument : Rat := ((9529014226837280656301 : Rat) / 346996749850000000000)
theorem q11EdgeS000G039082P02U_exact : q11EdgeS000G039082X - pinnedEdge 2 = q11EdgeS000G039082P02U := by
  have hBridge1 : q11EdgeS000G039082X = N3.frac (12031310268949491778801) (5004592084224422245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031310268949491778801 : Int) * 32 - (16 : Int) * 5004592084224422245000) * (5004592084224422245000 : Int) = (9529014226837280656301 : Int) * 5004592084224422245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G039082X - pinnedEdge 2) = N3.frac (9529014226837280656301) (5004592084224422245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G039082P02U = N3.frac (9529014226837280656301) (5004592084224422245000) := rfl
  have hInt9 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9529014226837280656301 : Int) * 5004592084224422245000 = (9529014226837280656301 : Int) * 5004592084224422245000 := rfl
  have hBridge12 : (q11EdgeS000G039082X - pinnedEdge 2) = q11EdgeS000G039082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G039082P02LogArgument_exact : q11EdgeS000G039082P02U ^ 2 + q11EdgeS000G039082Y ^ 2 = q11EdgeS000G039082P02LogArgument := by
  have hBridge1 : q11EdgeS000G039082P02U = N3.frac (9529014226837280656301) (5004592084224422245000) := rfl
  have hInt2 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9529014226837280656301 : Int) * (9529014226837280656301 : Int) * (25045941929481746637651382504050840025000000 : Int) = (90802112135267297646794729973467833291002601 : Int) * 5004592084224422245000 * 5004592084224422245000 := rfl
  have hBridge6 : (q11EdgeS000G039082P02U * q11EdgeS000G039082P02U) = N3.frac (90802112135267297646794729973467833291002601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02U ^ 2) = (q11EdgeS000G039082P02U * q11EdgeS000G039082P02U) := pow_two q11EdgeS000G039082P02U
  have hBridge8 : (q11EdgeS000G039082P02U ^ 2) = N3.frac (90802112135267297646794729973467833291002601) (25045941929481746637651382504050840025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt10 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69399349970000000 : Int) * (69399349970000000 : Int) * (1001837677179269865506055300162033601 : Int) = (4816269776258539000900000000000000 : Int) * 1000918416844884449 * 1000918416844884449 := rfl
  have hBridge14 : (q11EdgeS000G039082Y * q11EdgeS000G039082Y) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G039082Y ^ 2) = (q11EdgeS000G039082Y * q11EdgeS000G039082Y) := pow_two q11EdgeS000G039082Y
  have hBridge16 : (q11EdgeS000G039082Y ^ 2) = N3.frac (4816269776258539000900000000000000) (1001837677179269865506055300162033601) := hBridge15.trans hBridge14
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001837677179269865506055300162033601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90802112135267297646794729973467833291002601 : Int) * 1001837677179269865506055300162033601 + (4816269776258539000900000000000000 : Int) * 25045941929481746637651382504050840025000000) * (25045941929481746637651382504050840025000000 : Int) = (90922518879673761121817229973467833291002601 : Int) * 25045941929481746637651382504050840025000000 * 1001837677179269865506055300162033601 := rfl
  have hBridge21 : ((q11EdgeS000G039082P02U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = N3.frac (90922518879673761121817229973467833291002601) (25045941929481746637651382504050840025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G039082P02LogArgument = N3.frac (90922518879673761121817229973467833291002601) (25045941929481746637651382504050840025000000) := rfl
  have hInt23 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90922518879673761121817229973467833291002601 : Int) * 25045941929481746637651382504050840025000000 = (90922518879673761121817229973467833291002601 : Int) * 25045941929481746637651382504050840025000000 := rfl
  have hBridge26 : ((q11EdgeS000G039082P02U ^ 2) + (q11EdgeS000G039082Y ^ 2)) = q11EdgeS000G039082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G039082P02AtanArgument_exact : q11EdgeS000G039082P02U / q11EdgeS000G039082Y = q11EdgeS000G039082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G039082P02U = N3.frac (9529014226837280656301) (5004592084224422245000) := rfl
  have hBridge2 : q11EdgeS000G039082Y = N3.frac (69399349970000000) (1000918416844884449) := rfl
  have hInt3 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69399349970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9529014226837280656301 : Int) * 1000918416844884449 * (346996749850000000000 : Int) = (9529014226837280656301 : Int) * 5004592084224422245000 * (69399349970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G039082P02U / q11EdgeS000G039082Y) = N3.frac (9529014226837280656301) (346996749850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G039082P02AtanArgument = N3.frac (9529014226837280656301) (346996749850000000000) := rfl
  have hInt10 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9529014226837280656301 : Int) * 346996749850000000000 = (9529014226837280656301 : Int) * 346996749850000000000 := rfl
  have hBridge13 : (q11EdgeS000G039082P02U / q11EdgeS000G039082Y) = q11EdgeS000G039082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G039082P02LogK : Int := 2
def q11EdgeS000G039082P02LogDown : Rat := ((997869904597 : Rat) / 1099511627776)
def q11EdgeS000G039082P02LogUp : Rat := ((498934952299 : Rat) / 549755813888)
def q11EdgeS000G039082P02LogY : Rat := ((-101641723179 : Rat) / 2097381532373)
theorem q11EdgeS000G039082P02LogK_exact : logRed q11EdgeS000G039082P02LogArgument = q11EdgeS000G039082P02LogK := by
  have hBridge1 : q11EdgeS000G039082P02LogArgument = N3.frac (90922518879673761121817229973467833291002601) (25045941929481746637651382504050840025000000) := rfl
  have hInt2 : (25045941929481746637651382504050840025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4633400704399838654321597406140184235242599 : Int) * 90922518879673761121817229973467833291002601 + (16820308224343360320229754058944103489699167 : Int) * 25045941929481746637651382504050840025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G039082P02LogArgument.num = (90922518879673761121817229973467833291002601 : Int) ∧ q11EdgeS000G039082P02LogArgument.den = (25045941929481746637651382504050840025000000 : Nat) := N3.canonical hInt2 (-4633400704399838654321597406140184235242599) (16820308224343360320229754058944103489699167) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90922518879673761121817229973467833291002601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90922518879673761121817229973467833291002601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90922518879673761121817229973467833291002601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25045941929481746637651382504050840025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25045941929481746637651382504050840025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25045941929481746637651382504050840025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90922518879673761121817229973467833291002601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (90922518879673761121817229973467833291002601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G039082P02LogArgument / pow2z (2 : Int)) = N3.frac (90922518879673761121817229973467833291002601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100183767717926986550605530016203360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100183767717926986550605530016203360099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90922518879673761121817229973467833291002601 : Int) * 3 ≤ (4 : Int) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127967514232686662836970430144409940526992197 rfl
  have hBridge42 : (q11EdgeS000G039082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100183767717926986550605530016203360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100183767717926986550605530016203360099999999 rfl
  have hInt45 : (2 : Int) * 100183767717926986550605530016203360100000000 ≤ (90922518879673761121817229973467833291002601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72400021203167310264240629887996779673007803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G039082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G039082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G039082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90922518879673761121817229973467833291002601 : Int) - (Nat.log2 25045941929481746637651382504050840025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G039082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G039082P02LogDown_exact : rdn (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK) = q11EdgeS000G039082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogArgument = N3.frac (90922518879673761121817229973467833291002601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90922518879673761121817229973467833291002601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (90922518879673761121817229973467833291002601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK) = N3.frac (90922518879673761121817229973467833291002601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100183767717926986550605530016203360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997869904597 : Int) * 100183767717926986550605530016203360100000000 ≤ (90922518879673761121817229973467833291002601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28378495021004005441487866228236540859845376 rfl
  have hInt18 : (90922518879673761121817229973467833291002601 : Int) * 1099511627776 < ((997869904597 : Int)+1) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71805272696922981109117663787966819240154623 rfl
  have hBridge19 : (rdn (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK)) = N3.frac (997869904597) 1099511627776 := root129_rdn_cert (997869904597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P02LogDown = N3.frac (997869904597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997869904597 : Int) * 1099511627776 = (997869904597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK)) = q11EdgeS000G039082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P02LogUp_exact : rup (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK) = q11EdgeS000G039082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G039082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G039082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G039082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogArgument = N3.frac (90922518879673761121817229973467833291002601) (25045941929481746637651382504050840025000000) := rfl
  have hInt10 : (25045941929481746637651382504050840025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100183767717926986550605530016203360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90922518879673761121817229973467833291002601 : Int) * 1 * (100183767717926986550605530016203360100000000 : Int) = (90922518879673761121817229973467833291002601 : Int) * 25045941929481746637651382504050840025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK) = N3.frac (90922518879673761121817229973467833291002601) (100183767717926986550605530016203360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100183767717926986550605530016203360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997869904598 : Int)-1) * 100183767717926986550605530016203360100000000 < (90922518879673761121817229973467833291002601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28378495021004005441487866228236540859845375 rfl
  have hInt18 : (90922518879673761121817229973467833291002601 : Int) * 1099511627776 ≤ (997869904598 : Int) * 100183767717926986550605530016203360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71805272696922981109117663787966819240154624 rfl
  have hBridge19 : (rup (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK)) = N3.frac (997869904598) 1099511627776 := root129_rup_cert (997869904598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G039082P02LogUp = N3.frac (498934952299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997869904598 : Int) * 549755813888 = (498934952299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G039082P02LogArgument / pow2z q11EdgeS000G039082P02LogK)) = q11EdgeS000G039082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G039082P02LogY_exact : logCoordinate q11EdgeS000G039082P02LogDown = q11EdgeS000G039082P02LogY := by
  have hBridge1 : q11EdgeS000G039082P02LogDown = N3.frac (997869904597) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997869904597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101641723179 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G039082P02LogDown - (1 : Rat)) = N3.frac (-101641723179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997869904597 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097381532373 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G039082P02LogDown + (1 : Rat)) = N3.frac (2097381532373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101641723179 : Int) * 1099511627776 * (2097381532373 : Int) = (-101641723179 : Int) * 1099511627776 * (2097381532373 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G039082P02LogDown - (1 : Rat)) / (q11EdgeS000G039082P02LogDown + (1 : Rat))) = N3.frac (-101641723179) (2097381532373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G039082P02LogDown = ((q11EdgeS000G039082P02LogDown - (1 : Rat)) / (q11EdgeS000G039082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G039082P02LogDown = N3.frac (-101641723179) (2097381532373) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt23 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101641723179 : Int) * 2097381532373 = (-101641723179 : Int) * 2097381532373 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G039082P02LogDown = q11EdgeS000G039082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G039082P02LogH0 : Rat := ((634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828 : Rat) / 634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865)
def q11EdgeS000G039082P02LogH1 : Rat := ((144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729 : Rat) / 432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555)
def q11EdgeS000G039082P02LogH2 : Rat := ((6565754055524767043153116971835904360612451671810427628025396822784399141728 : Rat) / 32773691971758039393888225560238114033136821758716834266192819087190330380265)
def q11EdgeS000G039082P02LogH3 : Rat := ((213253676098426486791370989846855431540044598953735 : Rat) / 1490048772064747435796937431585938337015938838807357)
def q11EdgeS000G039082P02LogH4 : Rat := ((48482081574749618309916788 : Rat) / 435501919941592051054101771)
def q11EdgeS000G039082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P02LogP1 : Rat := ((10331039890796465866041 : Rat) / 4399009292339313647011129)
def q11EdgeS000G039082P02LogP2 : Rat := ((106730385225227853366820292626748440157013681 : Rat) / 19351282754087629036323862747869329052155049854641)
def q11EdgeS000G039082P02LogP3 : Rat := ((1102635867321902696172991898661770898278762444838236853457950306921 : Rat) / 85126472653916985438670715740878218267887848723939829262838491135559299689)
def q11EdgeS000G039082P02LogP4 : Rat := ((11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761 : Rat) / 374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881)
def q11EdgeS000G039082P02LogP5 : Rat := ((117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201 : Rat) / 1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649)
def q11EdgeS000G039082P02LogP6 : Rat := ((1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241 : Rat) / 7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721)
theorem q11EdgeS000G039082P02LogH6_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 6 0 = q11EdgeS000G039082P02LogH6 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G039082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G039082P02LogH5_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 5 1 = q11EdgeS000G039082P02LogH5 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10331039890796465866041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4399009292339313647011129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH6)) = q11EdgeS000G039082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 5 0 q11EdgeS000G039082P02LogH6 q11EdgeS000G039082P02LogH5 q11EdgeS000G039082P02LogH6_exact hBridge32
theorem q11EdgeS000G039082P02LogH4_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 4 2 = q11EdgeS000G039082P02LogH4 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH4 = N3.frac (48482081574749618309916788) (435501919941592051054101771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48389102215732450117122419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10331039890796465866041 : Int) * (1 : Int) * (48389102215732450117122419 : Int) = (10331039890796465866041 : Int) * 4399009292339313647011129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH5) = N3.frac (10331039890796465866041) (48389102215732450117122419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48389102215732450117122419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435501919941592051054101771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48389102215732450117122419 + (10331039890796465866041 : Int) * 9) * (435501919941592051054101771 : Int) = (48482081574749618309916788 : Int) * 9 * 48389102215732450117122419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH5)) = N3.frac (48482081574749618309916788) (435501919941592051054101771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435501919941592051054101771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435501919941592051054101771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48482081574749618309916788 : Int) * 435501919941592051054101771 = (48482081574749618309916788 : Int) * 435501919941592051054101771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH5)) = q11EdgeS000G039082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 4 1 q11EdgeS000G039082P02LogH5 q11EdgeS000G039082P02LogH4 q11EdgeS000G039082P02LogH5_exact hBridge32
theorem q11EdgeS000G039082P02LogH3_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 3 3 = q11EdgeS000G039082P02LogH3 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH3 = N3.frac (213253676098426486791370989846855431540044598953735) (1490048772064747435796937431585938337015938838807357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P02LogH4 = N3.frac (48482081574749618309916788) (435501919941592051054101771) := rfl
  have hInt19 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435501919941592051054101771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212864110294963919399562490226562619573705548401051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10331039890796465866041 : Int) * (48482081574749618309916788 : Int) * (212864110294963919399562490226562619573705548401051 : Int) = (55652257637509627401214231470401709477007221812 : Int) * 4399009292339313647011129 * 435501919941592051054101771 := rfl
  have hBridge23 : ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH4) = N3.frac (55652257637509627401214231470401709477007221812) (212864110294963919399562490226562619573705548401051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212864110294963919399562490226562619573705548401051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1490048772064747435796937431585938337015938838807357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212864110294963919399562490226562619573705548401051 + (55652257637509627401214231470401709477007221812 : Int) * 7) * (1490048772064747435796937431585938337015938838807357 : Int) = (213253676098426486791370989846855431540044598953735 : Int) * 7 * 212864110294963919399562490226562619573705548401051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH4)) = N3.frac (213253676098426486791370989846855431540044598953735) (1490048772064747435796937431585938337015938838807357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1490048772064747435796937431585938337015938838807357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1490048772064747435796937431585938337015938838807357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213253676098426486791370989846855431540044598953735 : Int) * 1490048772064747435796937431585938337015938838807357 = (213253676098426486791370989846855431540044598953735 : Int) * 1490048772064747435796937431585938337015938838807357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH4)) = q11EdgeS000G039082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 3 2 q11EdgeS000G039082P02LogH4 q11EdgeS000G039082P02LogH3 q11EdgeS000G039082P02LogH4_exact hBridge32
theorem q11EdgeS000G039082P02LogH2_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 2 4 = q11EdgeS000G039082P02LogH2 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH2 = N3.frac (6565754055524767043153116971835904360612451671810427628025396822784399141728) (32773691971758039393888225560238114033136821758716834266192819087190330380265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P02LogH3 = N3.frac (213253676098426486791370989846855431540044598953735) (1490048772064747435796937431585938337015938838807357) := rfl
  have hInt19 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1490048772064747435796937431585938337015938838807357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6554738394351607878777645112047622806627364351743366853238563817438066076053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10331039890796465866041 : Int) * (213253676098426486791370989846855431540044598953735 : Int) * (6554738394351607878777645112047622806627364351743366853238563817438066076053 : Int) = (2203132234631832875094371957656310797017464013412154957366601069266613135 : Int) * 4399009292339313647011129 * 1490048772064747435796937431585938337015938838807357 := rfl
  have hBridge23 : ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH3) = N3.frac (2203132234631832875094371957656310797017464013412154957366601069266613135) (6554738394351607878777645112047622806627364351743366853238563817438066076053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6554738394351607878777645112047622806627364351743366853238563817438066076053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32773691971758039393888225560238114033136821758716834266192819087190330380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6554738394351607878777645112047622806627364351743366853238563817438066076053 + (2203132234631832875094371957656310797017464013412154957366601069266613135 : Int) * 5) * (32773691971758039393888225560238114033136821758716834266192819087190330380265 : Int) = (6565754055524767043153116971835904360612451671810427628025396822784399141728 : Int) * 5 * 6554738394351607878777645112047622806627364351743366853238563817438066076053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH3)) = N3.frac (6565754055524767043153116971835904360612451671810427628025396822784399141728) (32773691971758039393888225560238114033136821758716834266192819087190330380265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32773691971758039393888225560238114033136821758716834266192819087190330380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32773691971758039393888225560238114033136821758716834266192819087190330380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6565754055524767043153116971835904360612451671810427628025396822784399141728 : Int) * 32773691971758039393888225560238114033136821758716834266192819087190330380265 = (6565754055524767043153116971835904360612451671810427628025396822784399141728 : Int) * 32773691971758039393888225560238114033136821758716834266192819087190330380265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH3)) = q11EdgeS000G039082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 2 3 q11EdgeS000G039082P02LogH3 q11EdgeS000G039082P02LogH2 q11EdgeS000G039082P02LogH3_exact hBridge32
theorem q11EdgeS000G039082P02LogH1_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 1 5 = q11EdgeS000G039082P02LogH1 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH1 = N3.frac (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729) (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P02LogH2 = N3.frac (6565754055524767043153116971835904360612451671810427628025396822784399141728) (32773691971758039393888225560238114033136821758716834266192819087190330380265) := rfl
  have hInt19 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32773691971758039393888225560238114033136821758716834266192819087190330380265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144171775528029977818372932015142947909942069547188559745820155392734435413569850290463955163256969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10331039890796465866041 : Int) * (6565754055524767043153116971835904360612451671810427628025396822784399141728 : Int) * (144171775528029977818372932015142947909942069547188559745820155392734435413569850290463955163256969185 : Int) = (67831067060785042195817944397622456612054042024484361033045207056394689486075397793360208621258848 : Int) * 4399009292339313647011129 * 32773691971758039393888225560238114033136821758716834266192819087190330380265 := rfl
  have hBridge23 : ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH2) = N3.frac (67831067060785042195817944397622456612054042024484361033045207056394689486075397793360208621258848) (144171775528029977818372932015142947909942069547188559745820155392734435413569850290463955163256969185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144171775528029977818372932015142947909942069547188559745820155392734435413569850290463955163256969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144171775528029977818372932015142947909942069547188559745820155392734435413569850290463955163256969185 + (67831067060785042195817944397622456612054042024484361033045207056394689486075397793360208621258848 : Int) * 3) * (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 : Int) = (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729 : Int) * 3 * 144171775528029977818372932015142947909942069547188559745820155392734435413569850290463955163256969185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH2)) = N3.frac (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729) (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729 : Int) * 432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 = (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729 : Int) * 432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH2)) = q11EdgeS000G039082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 1 4 q11EdgeS000G039082P02LogH2 q11EdgeS000G039082P02LogH1 q11EdgeS000G039082P02LogH2_exact hBridge32
theorem q11EdgeS000G039082P02LogH0_exact : hsum (q11EdgeS000G039082P02LogY ^ 2) 0 6 = q11EdgeS000G039082P02LogH0 := by
  have hBridge1 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt2 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge6 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge8 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G039082P02LogH0 = N3.frac (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828) (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G039082P02LogH1 = N3.frac (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729) (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555) := rfl
  have hInt19 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10331039890796465866041 : Int) * (144375268729212332944960385848335815279778231673262012828919291013903619482028076483844035789120745729 : Int) * (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) = (497182220161984064459220375647911569157397575788512556987107035548816297657231217172473895349258759420800261134322578962963 : Int) * 4399009292339313647011129 * 432515326584089933455118796045428843729826208641565679237460466178203306240709550871391865489770907555 := rfl
  have hBridge23 : ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH1) = N3.frac (497182220161984064459220375647911569157397575788512556987107035548816297657231217172473895349258759420800261134322578962963) (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 + (497182220161984064459220375647911569157397575788512556987107035548816297657231217172473895349258759420800261134322578962963 : Int) * 1) * (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) = (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828 : Int) * 1 * 634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH1)) = N3.frac (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828) (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828 : Int) * 634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 = (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828 : Int) * 634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G039082P02LogY ^ 2) * q11EdgeS000G039082P02LogH1)) = q11EdgeS000G039082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 0 5 q11EdgeS000G039082P02LogH1 q11EdgeS000G039082P02LogH0 q11EdgeS000G039082P02LogH1_exact hBridge32
theorem q11EdgeS000G039082P02LogP0_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P02LogP0 := by
  have hBridge1 : q11EdgeS000G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G039082P02LogP1_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P02LogP1 := by
  have hBridge1 : q11EdgeS000G039082P02LogP1 = N3.frac (10331039890796465866041) (4399009292339313647011129) := rfl
  have hBridge2 : q11EdgeS000G039082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt4 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge8 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge10 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10331039890796465866041 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 1 * 4399009292339313647011129 := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogP0 * (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10331039890796465866041 : Int) * 4399009292339313647011129 = (10331039890796465866041 : Int) * 4399009292339313647011129 := rfl
  have hBridge19 : (q11EdgeS000G039082P02LogP0 * (q11EdgeS000G039082P02LogY ^ 2)) = q11EdgeS000G039082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 0 q11EdgeS000G039082P02LogP0 q11EdgeS000G039082P02LogP1 q11EdgeS000G039082P02LogP0_exact hBridge19
theorem q11EdgeS000G039082P02LogP2_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P02LogP2 := by
  have hBridge1 : q11EdgeS000G039082P02LogP2 = N3.frac (106730385225227853366820292626748440157013681) (19351282754087629036323862747869329052155049854641) := rfl
  have hBridge2 : q11EdgeS000G039082P02LogP1 = N3.frac (10331039890796465866041) (4399009292339313647011129) := rfl
  have hBridge3 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt4 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge8 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge10 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge9.trans hBridge8
  have hInt11 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19351282754087629036323862747869329052155049854641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10331039890796465866041 : Int) * (10331039890796465866041 : Int) * (19351282754087629036323862747869329052155049854641 : Int) = (106730385225227853366820292626748440157013681 : Int) * 4399009292339313647011129 * 4399009292339313647011129 := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogP1 * (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (106730385225227853366820292626748440157013681) (19351282754087629036323862747869329052155049854641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19351282754087629036323862747869329052155049854641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19351282754087629036323862747869329052155049854641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106730385225227853366820292626748440157013681 : Int) * 19351282754087629036323862747869329052155049854641 = (106730385225227853366820292626748440157013681 : Int) * 19351282754087629036323862747869329052155049854641 := rfl
  have hBridge19 : (q11EdgeS000G039082P02LogP1 * (q11EdgeS000G039082P02LogY ^ 2)) = q11EdgeS000G039082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 1 q11EdgeS000G039082P02LogP1 q11EdgeS000G039082P02LogP2 q11EdgeS000G039082P02LogP1_exact hBridge19
theorem q11EdgeS000G039082P02LogP3_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P02LogP3 := by
  have hBridge1 : q11EdgeS000G039082P02LogP3 = N3.frac (1102635867321902696172991898661770898278762444838236853457950306921) (85126472653916985438670715740878218267887848723939829262838491135559299689) := rfl
  have hBridge2 : q11EdgeS000G039082P02LogP2 = N3.frac (106730385225227853366820292626748440157013681) (19351282754087629036323862747869329052155049854641) := rfl
  have hBridge3 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt4 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge8 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge10 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge9.trans hBridge8
  have hInt11 : (19351282754087629036323862747869329052155049854641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85126472653916985438670715740878218267887848723939829262838491135559299689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106730385225227853366820292626748440157013681 : Int) * (10331039890796465866041 : Int) * (85126472653916985438670715740878218267887848723939829262838491135559299689 : Int) = (1102635867321902696172991898661770898278762444838236853457950306921 : Int) * 19351282754087629036323862747869329052155049854641 * 4399009292339313647011129 := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogP2 * (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (1102635867321902696172991898661770898278762444838236853457950306921) (85126472653916985438670715740878218267887848723939829262838491135559299689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85126472653916985438670715740878218267887848723939829262838491135559299689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85126472653916985438670715740878218267887848723939829262838491135559299689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1102635867321902696172991898661770898278762444838236853457950306921 : Int) * 85126472653916985438670715740878218267887848723939829262838491135559299689 = (1102635867321902696172991898661770898278762444838236853457950306921 : Int) * 85126472653916985438670715740878218267887848723939829262838491135559299689 := rfl
  have hBridge19 : (q11EdgeS000G039082P02LogP2 * (q11EdgeS000G039082P02LogY ^ 2)) = q11EdgeS000G039082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 2 q11EdgeS000G039082P02LogP2 q11EdgeS000G039082P02LogP3 q11EdgeS000G039082P02LogP2_exact hBridge19
theorem q11EdgeS000G039082P02LogP4_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P02LogP4 := by
  have hBridge1 : q11EdgeS000G039082P02LogP4 = N3.frac (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761) (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881) := rfl
  have hBridge2 : q11EdgeS000G039082P02LogP3 = N3.frac (1102635867321902696172991898661770898278762444838236853457950306921) (85126472653916985438670715740878218267887848723939829262838491135559299689) := rfl
  have hBridge3 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt4 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge8 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge10 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge9.trans hBridge8
  have hInt11 : (85126472653916985438670715740878218267887848723939829262838491135559299689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1102635867321902696172991898661770898278762444838236853457950306921 : Int) * (10331039890796465866041 : Int) * (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 : Int) = (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761 : Int) * 85126472653916985438670715740878218267887848723939829262838491135559299689 * 4399009292339313647011129 := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogP3 * (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761) (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761 : Int) * 374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 = (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761 : Int) * 374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 := rfl
  have hBridge19 : (q11EdgeS000G039082P02LogP3 * (q11EdgeS000G039082P02LogY ^ 2)) = q11EdgeS000G039082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 3 q11EdgeS000G039082P02LogP3 q11EdgeS000G039082P02LogP4 q11EdgeS000G039082P02LogP3_exact hBridge19
theorem q11EdgeS000G039082P02LogP5_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P02LogP5 := by
  have hBridge1 : q11EdgeS000G039082P02LogP5 = N3.frac (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201) (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649) := rfl
  have hBridge2 : q11EdgeS000G039082P02LogP4 = N3.frac (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761) (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881) := rfl
  have hBridge3 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt4 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge8 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge10 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge9.trans hBridge8
  have hInt11 : (374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11391375130325536055856138047956947657080751424894074577207961864079463275468576021169761 : Int) * (10331039890796465866041 : Int) * (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 : Int) = (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201 : Int) * 374472144228649293034734888351020643921927453369320934404727676344764767307973637118088195229238881 * 4399009292339313647011129 := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogP4 * (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201) (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201 : Int) * 1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 = (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201 : Int) * 1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 := rfl
  have hBridge19 : (q11EdgeS000G039082P02LogP4 * (q11EdgeS000G039082P02LogY ^ 2)) = q11EdgeS000G039082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 4 q11EdgeS000G039082P02LogP4 q11EdgeS000G039082P02LogP5 q11EdgeS000G039082P02LogP4_exact hBridge19
theorem q11EdgeS000G039082P02LogP6_exact : (q11EdgeS000G039082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P02LogP6 := by
  have hBridge1 : q11EdgeS000G039082P02LogP6 = N3.frac (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241) (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721) := rfl
  have hBridge2 : q11EdgeS000G039082P02LogP5 = N3.frac (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201) (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649) := rfl
  have hBridge3 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hInt4 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge8 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge10 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge9.trans hBridge8
  have hInt11 : (1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117684750882419903137255667591774989588014965428134750051269642718228873494490467763140819303548309644745986201 : Int) * (10331039890796465866041 : Int) * (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 : Int) = (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241 : Int) * 1647306442184055921631330146609430600923088385355435594394893391765051901523361832235921866174695421405050501271015206506649 * 4399009292339313647011129 := rfl
  have hBridge15 : (q11EdgeS000G039082P02LogP5 * (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241) (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241 : Int) * 7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 = (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241 : Int) * 7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 := rfl
  have hBridge19 : (q11EdgeS000G039082P02LogP5 * (q11EdgeS000G039082P02LogY ^ 2)) = q11EdgeS000G039082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02LogY ^ 2) 5 q11EdgeS000G039082P02LogP5 q11EdgeS000G039082P02LogP6 q11EdgeS000G039082P02LogP5_exact hBridge19
def q11EdgeS000G039082P02LogPositive : QI := ⟨((354398954951 : Rat) / 274877906944), ((708797909903 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082P02LogPositive_exact : logPos q11EdgeS000G039082P02LogArgument q11EdgeS000G039082P02LogK = q11EdgeS000G039082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G039082P02LogArgument q11EdgeS000G039082P02LogK q11EdgeS000G039082P02LogDown q11EdgeS000G039082P02LogUp q11EdgeS000G039082P02LogY q11EdgeS000G039082P02LogH0 q11EdgeS000G039082P02LogP6 q11EdgeS000G039082P02LogPositive
    q11EdgeS000G039082P02LogDown_exact q11EdgeS000G039082P02LogUp_exact q11EdgeS000G039082P02LogY_exact q11EdgeS000G039082P02LogH0_exact q11EdgeS000G039082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02LogDown = N3.frac (997869904597) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G039082P02LogUp = N3.frac (498934952299) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G039082P02LogY = N3.frac (-101641723179) (2097381532373) := rfl
  have hBridge7 : q11EdgeS000G039082P02LogH0 = N3.frac (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828) (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865) := rfl
  have hBridge8 : q11EdgeS000G039082P02LogP6 = N3.frac (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241) (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997869904597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997869904596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G039082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097381532373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097381532372 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101641723179 : Int) * 1 < (0 : Int) * 2097381532373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101641723178 rfl
  have hBridge16 : q11EdgeS000G039082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G039082P02LogY) = N3.frac (101641723179) (2097381532373) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101641723179) (2097381532373))
  have hInt18 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101641723179 : Int) * (634710162461023513892521326820278692924546425937631216399021062865093798384151536628002392372606996000365243250475177084022828 : Int) * (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) = (-64513034631761469376073513459020555189868693759286537616218344078324220477231567986730898265286261310027884237357796109385252707292730212 : Int) * 2097381532373 * 634212980240861529828062106444630781355389028361842703842033955829544982086494305410829918477257737240944442989340854505059865 := rfl
  have hBridge22 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0) = N3.frac (-64513034631761469376073513459020555189868693759286537616218344078324220477231567986730898265286261310027884237357796109385252707292730212) (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64513034631761469376073513459020555189868693759286537616218344078324220477231567986730898265286261310027884237357796109385252707292730212 : Int) * (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) = (-129026069263522938752147026918041110379737387518573075232436688156648440954463135973461796530572522620055768474715592218770505414585460424 : Int) * 1 * 1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) = N3.frac (-129026069263522938752147026918041110379737387518573075232436688156648440954463135973461796530572522620055768474715592218770505414585460424) (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15198709559184128765618850852224799688968559875185493571642408396868846744800774651133100569096902291003973756480118521144957432759051524528543033347831036848933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101641723179 : Int) * (1215805855904724606072310354133237321518635957685653128308634242114902067360531526751208056361228750186781407265404802835038100500241 : Int) * (15198709559184128765618850852224799688968559875185493571642408396868846744800774651133100569096902291003973756480118521144957432759051524528543033347831036848933 : Int) = (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * 2097381532373 * 7246516346498076330146244646670346688148735239510068942146646441172224273329557951491095447097091960680408267820261438846310922923382330172115496721 := rfl
  have hBridge32 : ((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) = N3.frac (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139) (15198709559184128765618850852224799688968559875185493571642408396868846744800774651133100569096902291003973756480118521144957432759051524528543033347831036848933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097381532373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101641723179 : Int) * (-101641723179 : Int) * (4399009292339313647011129 : Int) = (10331039890796465866041 : Int) * 2097381532373 * 2097381532373 := rfl
  have hBridge37 : (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) = N3.frac (10331039890796465866041) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G039082P02LogY ^ 2) = (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogY) := pow_two q11EdgeS000G039082P02LogY
  have hBridge39 : (q11EdgeS000G039082P02LogY ^ 2) = N3.frac (10331039890796465866041) (4399009292339313647011129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4399009292339313647011129 - (10331039890796465866041 : Int) * 1) * (4399009292339313647011129 : Int) = (4388678252448517181145088 : Int) * 1 * 4399009292339313647011129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2)) = N3.frac (4388678252448517181145088) (4399009292339313647011129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15198709559184128765618850852224799688968559875185493571642408396868846744800774651133100569096902291003973756480118521144957432759051524528543033347831036848933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4399009292339313647011129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15163015505293858118765635132528059603604251403772124482711031442672122355556077232251784337943273280823933720728026311423874334800163829641951319391277233995776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4388678252448517181145088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * 4399009292339313647011129 * (15163015505293858118765635132528059603604251403772124482711031442672122355556077232251784337943273280823933720728026311423874334800163829641951319391277233995776 : Int) = (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * 15198709559184128765618850852224799688968559875185493571642408396868846744800774651133100569096902291003973756480118521144957432759051524528543033347831036848933 * (4388678252448517181145088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))) = N3.frac (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139) (15163015505293858118765635132528059603604251403772124482711031442672122355556077232251784337943273280823933720728026311423874334800163829641951319391277233995776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15163015505293858118765635132528059603604251403772124482711031442672122355556077232251784337943273280823933720728026311423874334800163829641951319391277233995776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * (7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 : Int) = (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * 1 * 15163015505293858118765635132528059603604251403772124482711031442672122355556077232251784337943273280823933720728026311423874334800163829641951319391277233995776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2)))) = N3.frac (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139) (7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G039082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G039082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G039082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G039082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498934952299 : Int) * 1099511627776 - (997869904597 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G039082P02LogUp - q11EdgeS000G039082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997869904597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997869904597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997869904597 : Int) = (1 : Int) * 1099511627776 * (997869904597 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G039082P02LogUp - q11EdgeS000G039082P02LogDown) / q11EdgeS000G039082P02LogDown) = N3.frac (1) (997869904597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-129026069263522938752147026918041110379737387518573075232436688156648440954463135973461796530572522620055768474715592218770505414585460424 : Int) * 7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 - (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * 1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645) * (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) = (-283126952087869641119482796579404821280146396030183183278949650395892983183643646621617284772778606651492352087900114569070082681522461945640340456214160755662171 : Int) * 1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 * 7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) = N3.frac (-283126952087869641119482796579404821280146396030183183278949650395892983183643646621617284772778606651492352087900114569070082681522461945640340456214160755662171) (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G039082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-283126952087869641119482796579404821280146396030183183278949650395892983183643646621617284772778606651492352087900114569070082681522461945640340456214160755662171 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880) * (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 : Int) = (358896313164747397366800191981794724833241769272170601710729668757551327855806025855662802117825228297377026213550540927245589012821072988310292675000884660466022380735873306517 : Int) * 2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogK : Rat) * L2.lo)) = N3.frac (358896313164747397366800191981794724833241769272170601710729668757551327855806025855662802117825228297377026213550540927245589012821072988310292675000884660466022380735873306517) (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-129026069263522938752147026918041110379737387518573075232436688156648440954463135973461796530572522620055768474715592218770505414585460424 : Int) * 7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 + (123576602245275181008631591471785966316908615900760712767361570112603339441353956632348522468502642654780980342254334353136017012963477144786139 : Int) * 1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645) * (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) = (-283126952087869545965499067717515444633820962754989119259315406810144152315234659917045914930231999743130051340865270387715219145685010030907240474336759270335141 : Int) * 1330186592348425326060485948031853947077370158207113208106194792806870050915904261110104719725505499685282644954742658327035700135800509645 * 7581507752646929059382817566264029801802125701886062241355515721336061177778038616125892168971636640411966860364013155711937167400081914820975659695638616997888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) = N3.frac (-283126952087869545965499067717515444633820962754989119259315406810144152315234659917045914930231999743130051340865270387715219145685010030907240474336759270335141) (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997869904597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-283126952087869545965499067717515444633820962754989119259315406810144152315234659917045914930231999743130051340865270387715219145685010030907240474336759270335141 : Int) * 997869904597 + (1 : Int) * 2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880) * (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) = (-283126952084944434714701412363901147717512806201288859618388227431770648965417826425689415142591708196835629725138459634385555597468321183696884789111590594536101 : Int) * 2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 * 997869904597 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogUp - q11EdgeS000G039082P02LogDown) / q11EdgeS000G039082P02LogDown)) = N3.frac (-283126952084944434714701412363901147717512806201288859618388227431770648965417826425689415142591708196835629725138459634385555597468321183696884789111590594536101) (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G039082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-283126952084944434714701412363901147717512806201288859618388227431770648965417826425689415142591708196835629725138459634385555597468321183696884789111590594536101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880) * (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 : Int) = (358896313165026366789199631334311071663453252212359736938691119310927964565407386873019353930671983152444628307520822065456051732407867926573389225560942609106676110934317838443 : Int) * 2918880484769067687862384763011651473693818395226133962921873552714383553444544867208468485054080106558607241240145064949095809449031537206075628982820867544186880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogUp - q11EdgeS000G039082P02LogDown) / q11EdgeS000G039082P02LogDown)) + ((q11EdgeS000G039082P02LogK : Rat) * L2.hi)) = N3.frac (358896313165026366789199631334311071663453252212359736938691119310927964565407386873019353930671983152444628307520822065456051732407867926573389225560942609106676110934317838443) (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417595819804 : Int) * 278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 ≤ (358896313164747397366800191981794724833241769272170601710729668757551327855806025855662802117825228297377026213550540927245589012821072988310292675000884660466022380735873306517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133864435375646645979443920981886707237321772813611439950330941146141078614402450056619992676033853644912545375428289839444446941432500668428962417835123830946883965414059016192 rfl
  have hInt115 : (358896313164747397366800191981794724833241769272170601710729668757551327855806025855662802117825228297377026213550540927245589012821072988310292675000884660466022380735873306517 : Int) * 1099511627776 < ((1417595819804 : Int)+1) * 278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144501699722721778232285582936918555680560993454750029597119463279898002333906958818699343743460785423558146423749362991546898411601665401181216432607845257053116034585940983807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogK : Rat) * L2.lo))) = N3.frac (1417595819804) 1099511627776 := root129_rdn_cert (1417595819804 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417595819806 : Int)-1) * 278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 < (358896313165026366789199631334311071663453252212359736938691119310927964565407386873019353930671983152444628307520822065456051732407867926573389225560942609106676110934317838443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162228423999416299922754401997886946213649530350929298524162338502091057924826713502919795391149355438771782418386533495493842272773049055358783126164744122204958766616719392767 rfl
  have hInt119 : (358896313165026366789199631334311071663453252212359736938691119310927964565407386873019353930671983152444628307520822065456051732407867926573389225560942609106676110934317838443 : Int) * 1099511627776 ≤ (1417595819806 : Int) * 278366135098368424211729503918805262917882766268361469547450404426039080948309408875319336419494639068470691799177652830991345353034166069610178850442969088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116137711098952124288975101920918316704233235917432171023288065923948023023482695372399541028345283629698909380791119335497503080261117014251395724278224965795041233383280607232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogUp - q11EdgeS000G039082P02LogDown) / q11EdgeS000G039082P02LogDown)) + ((q11EdgeS000G039082P02LogK : Rat) * L2.hi))) = N3.frac (1417595819806) 1099511627776 := root129_rup_cert (1417595819806 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G039082P02LogPositive.lo = N3.frac (354398954951) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G039082P02LogPositive.hi = N3.frac (708797909903) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417595819804 : Int) * 274877906944 = (354398954951 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogK : Rat) * L2.lo))) = q11EdgeS000G039082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417595819806 : Int) * 549755813888 = (708797909903 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G039082P02LogY * q11EdgeS000G039082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G039082P02LogY) * q11EdgeS000G039082P02LogP6) / ((1 : Rat) - (q11EdgeS000G039082P02LogY ^ 2))))) + ((q11EdgeS000G039082P02LogUp - q11EdgeS000G039082P02LogDown) / q11EdgeS000G039082P02LogDown)) + ((q11EdgeS000G039082P02LogK : Rat) * L2.hi))) = q11EdgeS000G039082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G039082P02LogValue : QI := ⟨((354398954951 : Rat) / 274877906944), ((708797909903 : Rat) / 549755813888)⟩
theorem q11EdgeS000G039082P02LogValue_exact : logI q11EdgeS000G039082P02LogArgument = q11EdgeS000G039082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G039082P02LogArgument q11EdgeS000G039082P02LogK q11EdgeS000G039082P02LogPositive q11EdgeS000G039082P02LogValue q11EdgeS000G039082P02LogK_exact q11EdgeS000G039082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02LogArgument = N3.frac (90922518879673761121817229973467833291002601) (25045941929481746637651382504050840025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25045941929481746637651382504050840025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25045941929481746637651382504050840024999999 rfl
  have hInt7 : (0 : Int) * 25045941929481746637651382504050840025000000 < (90922518879673761121817229973467833291002601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90922518879673761121817229973467833291002600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G039082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P02LogPositive.lo = N3.frac (354398954951) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G039082P02LogPositive.hi = N3.frac (708797909903) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G039082P02LogValue.lo = N3.frac (354398954951) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G039082P02LogValue.hi = N3.frac (708797909903) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354398954951 : Int) * 274877906944 = (354398954951 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G039082P02LogPositive.lo = q11EdgeS000G039082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708797909903 : Int) * 549755813888 = (708797909903 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G039082P02LogPositive.hi = q11EdgeS000G039082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G039082P02AtanMagnitude : Rat := ((9529014226837280656301 : Rat) / 346996749850000000000)
def q11EdgeS000G039082P02AtanReduced : Rat := ((346996749850000000000 : Rat) / 9529014226837280656301)
def q11EdgeS000G039082P02AtanRatio : Rat := ((346996749850000000000 : Rat) / 9529014226837280656301)
def q11EdgeS000G039082P02AtanDown : Rat := ((20019225083 : Rat) / 549755813888)
def q11EdgeS000G039082P02AtanUp : Rat := ((40038450167 : Rat) / 1099511627776)
def q11EdgeS000G039082P02AtanIndex : Nat := 0
theorem q11EdgeS000G039082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G039082P02AtanArgument = q11EdgeS000G039082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G039082P02AtanArgument = N3.frac (9529014226837280656301) (346996749850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (0 : Int) * 346996749850000000000 ≤ (9529014226837280656301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9529014226837280656301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G039082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G039082P02AtanMagnitude = N3.frac (9529014226837280656301) (346996749850000000000) := rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9529014226837280656301 : Int) * 346996749850000000000 = (9529014226837280656301 : Int) * 346996749850000000000 := rfl
  have hBridge11 : q11EdgeS000G039082P02AtanArgument = q11EdgeS000G039082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G039082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G039082P02AtanMagnitude = q11EdgeS000G039082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G039082P02AtanMagnitude = N3.frac (9529014226837280656301) (346996749850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt5 : (1 : Int) * 346996749850000000000 < (9529014226837280656301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9182017476987280656300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (346996749850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 346996749850000000000 * (9529014226837280656301 : Int) = (346996749850000000000 : Int) * 1 * (9529014226837280656301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G039082P02AtanMagnitude) = N3.frac (346996749850000000000) (9529014226837280656301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G039082P02AtanReduced = N3.frac (346996749850000000000) (9529014226837280656301) := rfl
  have hInt14 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (346996749850000000000 : Int) * 9529014226837280656301 = (346996749850000000000 : Int) * 9529014226837280656301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G039082P02AtanMagnitude) = q11EdgeS000G039082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G039082P02AtanIndex_exact : atIdx q11EdgeS000G039082P02AtanReduced = q11EdgeS000G039082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G039082P02AtanReduced = N3.frac (346996749850000000000) (9529014226837280656301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9529014226837280656301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9529014226837280656300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (346996749850000000000 : Int) * 8 < (1 : Int) * 9529014226837280656301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753040228037280656300 rfl
  have hBridge13 : q11EdgeS000G039082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G039082P02AtanIndex]
theorem q11EdgeS000G039082P02AtanRatio_exact : (q11EdgeS000G039082P02AtanReduced - (q11EdgeS000G039082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G039082P02AtanReduced * ((q11EdgeS000G039082P02AtanIndex : Rat) / 4)) = q11EdgeS000G039082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G039082P02AtanReduced = N3.frac (346996749850000000000) (9529014226837280656301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G039082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G039082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G039082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((346996749850000000000 : Int) * 1 - (0 : Int) * 9529014226837280656301) * (9529014226837280656301 : Int) = (346996749850000000000 : Int) * 9529014226837280656301 * 1 := rfl
  have hBridge16 : (q11EdgeS000G039082P02AtanReduced - ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (346996749850000000000) (9529014226837280656301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346996749850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9529014226837280656301 * 1 := rfl
  have hBridge22 : (q11EdgeS000G039082P02AtanReduced * ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G039082P02AtanReduced * ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (346996749850000000000 : Int) * 1 * (9529014226837280656301 : Int) = (346996749850000000000 : Int) * 9529014226837280656301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P02AtanReduced - ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P02AtanReduced * ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (346996749850000000000) (9529014226837280656301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G039082P02AtanRatio = N3.frac (346996749850000000000) (9529014226837280656301) := rfl
  have hInt35 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9529014226837280656301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (346996749850000000000 : Int) * 9529014226837280656301 = (346996749850000000000 : Int) * 9529014226837280656301 := rfl
  have hBridge38 : ((q11EdgeS000G039082P02AtanReduced - ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G039082P02AtanReduced * ((q11EdgeS000G039082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G039082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G039082P02AtanDown_exact : rdn q11EdgeS000G039082P02AtanRatio = q11EdgeS000G039082P02AtanDown := by
  have hBridge1 : q11EdgeS000G039082P02AtanRatio = N3.frac (346996749850000000000) (9529014226837280656301) := rfl
  have hInt2 : 0 < (9529014226837280656301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40038450166 : Int) * 9529014226837280656301 ≤ (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8225502485336637604034 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 < ((40038450166 : Int)+1) * 9529014226837280656301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1303511741500643052266 rfl
  have hBridge5 : (rdn q11EdgeS000G039082P02AtanRatio) = N3.frac (40038450166) 1099511627776 := root129_rdn_cert (40038450166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40038450166 : Int) * 549755813888 = (20019225083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G039082P02AtanRatio) = q11EdgeS000G039082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G039082P02AtanUp_exact : rup q11EdgeS000G039082P02AtanRatio = q11EdgeS000G039082P02AtanUp := by
  have hBridge1 : q11EdgeS000G039082P02AtanRatio = N3.frac (346996749850000000000) (9529014226837280656301) := rfl
  have hInt2 : 0 < (9529014226837280656301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40038450167 : Int)-1) * 9529014226837280656301 < (346996749850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8225502485336637604033 rfl
  have hInt4 : (346996749850000000000 : Int) * 1099511627776 ≤ (40038450167 : Int) * 9529014226837280656301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303511741500643052267 rfl
  have hBridge5 : (rup q11EdgeS000G039082P02AtanRatio) = N3.frac (40038450167) 1099511627776 := root129_rup_cert (40038450167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G039082P02AtanUp = N3.frac (40038450167) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40038450167 : Int) * 1099511627776 = (40038450167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G039082P02AtanRatio) = q11EdgeS000G039082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G039082P02AtanH0 : Rat := ((793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247 : Rat) / (315 * 2 ^ 390))
def q11EdgeS000G039082P02AtanH1 : Rat := ((875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817 : Rat) / (315 * 2 ^ 312))
def q11EdgeS000G039082P02AtanH2 : Rat := ((1737594424732210954010546398088299392529847666502729902372568525661147367 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G039082P02AtanH3 : Rat := ((821247715116169137596625355367108493885884435405 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G039082P02AtanH4 : Rat := ((301903552689446898475453 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G039082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G039082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G039082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G039082P02AtanP1 : Rat := ((400769372923816356889 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G039082P02AtanP2 : Rat := ((160616090273748987240901468671664217758321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G039082P02AtanP3 : Rat := ((64370009780485461076621630418363481346339958698604084485423369 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G039082P02AtanP4 : Rat := ((25797528454825084019125471962019635987894316008920385714889217647353250974364739041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G039082P02AtanP5 : Rat := ((10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G039082P02AtanP6 : Rat := ((4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G039082P02AtanH6_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 6 0 = q11EdgeS000G039082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G039082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G039082P02AtanH5_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 5 1 = q11EdgeS000G039082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-400769372923816356889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH6)) = q11EdgeS000G039082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P02AtanDown ^ 2) 5 0 q11EdgeS000G039082P02AtanH6 q11EdgeS000G039082P02AtanH5 q11EdgeS000G039082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53396789cdf40ce5 : q11EdgeS000G039082P02AtanH4 = N3.frac (301903552689446898475453) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanH4_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 4 2 = q11EdgeS000G039082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH4 = N3.frac (301903552689446898475453) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53396789cdf40ce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-400769372923816356889 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-36433579356710577899 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH5) = N3.frac (-36433579356710577899) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-36433579356710577899 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301903552689446898475453 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH5)) = N3.frac (301903552689446898475453) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301903552689446898475453 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301903552689446898475453 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH5)) = q11EdgeS000G039082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P02AtanDown ^ 2) 4 1 q11EdgeS000G039082P02AtanH5 q11EdgeS000G039082P02AtanH4 q11EdgeS000G039082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec148c7ecf2e7455 : q11EdgeS000G039082P02AtanH3 = N3.frac (821247715116169137596625355367108493885884435405) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanH3_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 3 3 = q11EdgeS000G039082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH3 = N3.frac (821247715116169137596625355367108493885884435405) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec148c7ecf2e7455
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P02AtanH4 = N3.frac (301903552689446898475453) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53396789cdf40ce5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-400769372923816356889 : Int) * (301903552689446898475453 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-120993697494821984706766147971529238653945717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH4) = N3.frac (-120993697494821984706766147971529238653945717) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-120993697494821984706766147971529238653945717 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821247715116169137596625355367108493885884435405 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH4)) = N3.frac (821247715116169137596625355367108493885884435405) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821247715116169137596625355367108493885884435405 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821247715116169137596625355367108493885884435405 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH4)) = q11EdgeS000G039082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P02AtanDown ^ 2) 3 2 q11EdgeS000G039082P02AtanH4 q11EdgeS000G039082P02AtanH3 q11EdgeS000G039082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f745d128f77bd69b : q11EdgeS000G039082P02AtanH2 = N3.frac (1737594424732210954010546398088299392529847666502729902372568525661147367) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanH2_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 2 4 = q11EdgeS000G039082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH2 = N3.frac (1737594424732210954010546398088299392529847666502729902372568525661147367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f745d128f77bd69b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P02AtanH3 = N3.frac (821247715116169137596625355367108493885884435405) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec148c7ecf2e7455
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-400769372923816356889 : Int) * (821247715116169137596625355367108493885884435405 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-329130931802224084602415841102204297566358896841501905677515747255045 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH3) = N3.frac (-329130931802224084602415841102204297566358896841501905677515747255045) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-329130931802224084602415841102204297566358896841501905677515747255045 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737594424732210954010546398088299392529847666502729902372568525661147367 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH3)) = N3.frac (1737594424732210954010546398088299392529847666502729902372568525661147367) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737594424732210954010546398088299392529847666502729902372568525661147367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737594424732210954010546398088299392529847666502729902372568525661147367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH3)) = q11EdgeS000G039082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P02AtanDown ^ 2) 2 3 q11EdgeS000G039082P02AtanH3 q11EdgeS000G039082P02AtanH2 q11EdgeS000G039082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64532fae79f51f83 : q11EdgeS000G039082P02AtanH1 = N3.frac (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanH1_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 1 5 = q11EdgeS000G039082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH1 = N3.frac (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64532fae79f51f83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P02AtanH2 = N3.frac (1737594424732210954010546398088299392529847666502729902372568525661147367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f745d128f77bd69b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-400769372923816356889 : Int) * (1737594424732210954010546398088299392529847666502729902372568525661147367 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-696374627995847603417076404282951845258402399504400151722165376039172808017830594673694661263 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH2) = N3.frac (-696374627995847603417076404282951845258402399504400151722165376039172808017830594673694661263) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-696374627995847603417076404282951845258402399504400151722165376039172808017830594673694661263 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH2)) = N3.frac (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH2)) = q11EdgeS000G039082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P02AtanDown ^ 2) 1 4 q11EdgeS000G039082P02AtanH2 q11EdgeS000G039082P02AtanH1 q11EdgeS000G039082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_413b81077ce1ac9c : q11EdgeS000G039082P02AtanH0 = N3.frac (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanH0_exact : hsum (-q11EdgeS000G039082P02AtanDown ^ 2) 0 6 = q11EdgeS000G039082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge8 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (-400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G039082P02AtanH0 = N3.frac (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_413b81077ce1ac9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G039082P02AtanH1 = N3.frac (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64532fae79f51f83
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-400769372923816356889 : Int) * (875392058073939928378916045266822407659757124348341462521869119082293136594198020000681848808817 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-350830326176781936601574264327951793250512140983199152046498791217143096754242715755737568130595600015434425201890313 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH1) = N3.frac (-350830326176781936601574264327951793250512140983199152046498791217143096754242715755737568130595600015434425201890313) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-350830326176781936601574264327951793250512140983199152046498791217143096754242715755737568130595600015434425201890313 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH1)) = N3.frac (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G039082P02AtanDown ^ 2)) * q11EdgeS000G039082P02AtanH1)) = q11EdgeS000G039082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G039082P02AtanDown ^ 2) 0 5 q11EdgeS000G039082P02AtanH1 q11EdgeS000G039082P02AtanH0 q11EdgeS000G039082P02AtanH1_exact hBridge33
theorem q11EdgeS000G039082P02AtanP0_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G039082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G039082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b70c5a95ae1ff3c4 : q11EdgeS000G039082P02AtanP1 = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanP1_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G039082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP1 = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b70c5a95ae1ff3c4
  have hBridge2 : q11EdgeS000G039082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge10 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (400769372923816356889 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02AtanP0 * (q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400769372923816356889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (400769372923816356889 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P02AtanP0 * (q11EdgeS000G039082P02AtanDown ^ 2)) = q11EdgeS000G039082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02AtanDown ^ 2) 0 q11EdgeS000G039082P02AtanP0 q11EdgeS000G039082P02AtanP1 q11EdgeS000G039082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0cd2f1dd58cea9bb : q11EdgeS000G039082P02AtanP2 = N3.frac (160616090273748987240901468671664217758321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanP2_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G039082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP2 = N3.frac (160616090273748987240901468671664217758321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cd2f1dd58cea9bb
  have hBridge2 : q11EdgeS000G039082P02AtanP1 = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b70c5a95ae1ff3c4
  have hBridge3 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge10 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400769372923816356889 : Int) * (400769372923816356889 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (160616090273748987240901468671664217758321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02AtanP1 * (q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (160616090273748987240901468671664217758321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160616090273748987240901468671664217758321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (160616090273748987240901468671664217758321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P02AtanP1 * (q11EdgeS000G039082P02AtanDown ^ 2)) = q11EdgeS000G039082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02AtanDown ^ 2) 1 q11EdgeS000G039082P02AtanP1 q11EdgeS000G039082P02AtanP2 q11EdgeS000G039082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f935cdc357fe218b : q11EdgeS000G039082P02AtanP3 = N3.frac (64370009780485461076621630418363481346339958698604084485423369) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanP3_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G039082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP3 = N3.frac (64370009780485461076621630418363481346339958698604084485423369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f935cdc357fe218b
  have hBridge2 : q11EdgeS000G039082P02AtanP2 = N3.frac (160616090273748987240901468671664217758321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cd2f1dd58cea9bb
  have hBridge3 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge10 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160616090273748987240901468671664217758321 : Int) * (400769372923816356889 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (64370009780485461076621630418363481346339958698604084485423369 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02AtanP2 * (q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (64370009780485461076621630418363481346339958698604084485423369) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64370009780485461076621630418363481346339958698604084485423369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (64370009780485461076621630418363481346339958698604084485423369 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P02AtanP2 * (q11EdgeS000G039082P02AtanDown ^ 2)) = q11EdgeS000G039082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02AtanDown ^ 2) 2 q11EdgeS000G039082P02AtanP2 q11EdgeS000G039082P02AtanP3 q11EdgeS000G039082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_719669ec78637cb4 : q11EdgeS000G039082P02AtanP4 = N3.frac (25797528454825084019125471962019635987894316008920385714889217647353250974364739041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanP4_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G039082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP4 = N3.frac (25797528454825084019125471962019635987894316008920385714889217647353250974364739041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_719669ec78637cb4
  have hBridge2 : q11EdgeS000G039082P02AtanP3 = N3.frac (64370009780485461076621630418363481346339958698604084485423369) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f935cdc357fe218b
  have hBridge3 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge10 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64370009780485461076621630418363481346339958698604084485423369 : Int) * (400769372923816356889 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (25797528454825084019125471962019635987894316008920385714889217647353250974364739041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02AtanP3 * (q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (25797528454825084019125471962019635987894316008920385714889217647353250974364739041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25797528454825084019125471962019635987894316008920385714889217647353250974364739041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (25797528454825084019125471962019635987894316008920385714889217647353250974364739041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P02AtanP3 * (q11EdgeS000G039082P02AtanDown ^ 2)) = q11EdgeS000G039082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02AtanDown ^ 2) 3 q11EdgeS000G039082P02AtanP3 q11EdgeS000G039082P02AtanP4 q11EdgeS000G039082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba574119ad59db5b : q11EdgeS000G039082P02AtanP5 = N3.frac (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanP5_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G039082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP5 = N3.frac (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba574119ad59db5b
  have hBridge2 : q11EdgeS000G039082P02AtanP4 = N3.frac (25797528454825084019125471962019635987894316008920385714889217647353250974364739041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_719669ec78637cb4
  have hBridge3 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge10 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25797528454825084019125471962019635987894316008920385714889217647353250974364739041 : Int) * (400769372923816356889 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02AtanP4 * (q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P02AtanP4 * (q11EdgeS000G039082P02AtanDown ^ 2)) = q11EdgeS000G039082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02AtanDown ^ 2) 4 q11EdgeS000G039082P02AtanP4 q11EdgeS000G039082P02AtanP5 q11EdgeS000G039082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aec4b94196641e73 : q11EdgeS000G039082P02AtanP6 = N3.frac (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanP6_exact : (q11EdgeS000G039082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G039082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G039082P02AtanP6 = N3.frac (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aec4b94196641e73
  have hBridge2 : q11EdgeS000G039082P02AtanP5 = N3.frac (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba574119ad59db5b
  have hBridge3 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20019225083 : Int) * (20019225083 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (400769372923816356889 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G039082P02AtanDown ^ 2) = (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanDown) := pow_two q11EdgeS000G039082P02AtanDown
  have hBridge10 : (q11EdgeS000G039082P02AtanDown ^ 2) = N3.frac (400769372923816356889) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10338859301824558046068973919704044874272699722283012902665263963274714746359832412793575003957807603449 : Int) * (400769372923816356889 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G039082P02AtanP5 * (q11EdgeS000G039082P02AtanDown ^ 2)) = N3.frac (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G039082P02AtanP5 * (q11EdgeS000G039082P02AtanDown ^ 2)) = q11EdgeS000G039082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G039082P02AtanDown ^ 2) 5 q11EdgeS000G039082P02AtanP5 q11EdgeS000G039082P02AtanP6 q11EdgeS000G039082P02AtanP5_exact hBridge19
def q11EdgeS000G039082P02AtanSeries : QI := ⟨((4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Rat) / (315 * 2 ^ 507)), ((4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Rat) / (315 * 2 ^ 507))⟩
def q11EdgeS000G039082P02AtanShifted : QI := ⟨((4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Rat) / (315 * 2 ^ 507)), ((4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Rat) / (315 * 2 ^ 507))⟩
def q11EdgeS000G039082P02AtanPositive : QI := ⟨((3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047 : Rat) / (6008148193359375 * 2 ^ 507)), ((3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929 : Rat) / (6008148193359375 * 2 ^ 507))⟩
def q11EdgeS000G039082P02AtanValue : QI := ⟨((1687088059401 : Rat) / 1099511627776), ((1687088059403 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9be88c4e2f8ff243 : q11EdgeS000G039082P02AtanSeries.lo = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d99dd5cc76932f0 : q11EdgeS000G039082P02AtanSeries.hi = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanSeries_exact : atser q11EdgeS000G039082P02AtanRatio = q11EdgeS000G039082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G039082P02AtanRatio q11EdgeS000G039082P02AtanDown q11EdgeS000G039082P02AtanUp q11EdgeS000G039082P02AtanH0 q11EdgeS000G039082P02AtanP6 q11EdgeS000G039082P02AtanSeries
    q11EdgeS000G039082P02AtanDown_exact q11EdgeS000G039082P02AtanUp_exact q11EdgeS000G039082P02AtanH0_exact q11EdgeS000G039082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02AtanDown = N3.frac (20019225083) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G039082P02AtanUp = N3.frac (40038450167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G039082P02AtanH0 = N3.frac (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_413b81077ce1ac9c
  have hBridge7 : q11EdgeS000G039082P02AtanP6 = N3.frac (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_aec4b94196641e73
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20019225083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20019225083 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G039082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (20019225083 : Int) * (793993614593135918982943874154567302517157031551600205673791096238376607816629523210355870130349303718646185859383520247 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (15895136885004741428931605854656309161563119083887617246212717629517375934403123615571086920669779260555906898758450479445580755501 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanH0) = N3.frac (15895136885004741428931605854656309161563119083887617246212717629517375934403123615571086920669779260555906898758450479445580755501) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20019225083 : Int) * (4143498159139793916900123031236120204237433973271916988219189998326643805177753789373351873842607323073556340513839171310161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (82949622278815688084657760592708130088273121085281512150051423916443475691821053933821304684614976116193623746028338246920309063968363 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) = N3.frac (82949622278815688084657760592708130088273121085281512150051423916443475691821053933821304684614976116193623746028338246920309063968363) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82949622278815688084657760592708130088273121085281512150051423916443475691821053933821304684614976116193623746028338246920309063968363 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6380740175293514468050596968669856160636393929637039396157801839726421207063157994909331129585767393553355672771410634378485312612951 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) / (13 : Rat)) = N3.frac (6380740175293514468050596968669856160636393929637039396157801839726421207063157994909331129585767393553355672771410634378485312612951) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((15895136885004741428931605854656309161563119083887617246212717629517375934403123615571086920669779260555906898758450479445580755501 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (6380740175293514468050596968669856160636393929637039396157801839726421207063157994909331129585767393553355672771410634378485312612951 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanH0) - ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) / (13 : Rat))) = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((15895136885004741428931605854656309161563119083887617246212717629517375934403123615571086920669779260555906898758450479445580755501 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (6380740175293514468050596968669856160636393929637039396157801839726421207063157994909331129585767393553355672771410634378485312612951 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (4804010346647770181091566479787080659665456572271333088901892684718500294193757921279885161975472727346379799279021655504763920576462845778182378915748109 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanH0) + ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) / (13 : Rat))) = N3.frac (4804010346647770181091566479787080659665456572271333088901892684718500294193757921279885161975472727346379799279021655504763920576462845778182378915748109) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40038450167 : Int) * 549755813888 - (20019225083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G039082P02AtanUp - q11EdgeS000G039082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((4804010346647770181091566479787080659665456572271333088901892684718500294193757921279885161975472727346379799279021655504763920576462845778182378915748109 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 507 : Nat) : Int)) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * ((315 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanH0) + ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P02AtanUp - q11EdgeS000G039082P02AtanDown)) = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G039082P02AtanSeries.lo = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9be88c4e2f8ff243
  have hBridge52 : q11EdgeS000G039082P02AtanSeries.hi = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d99dd5cc76932f0
  have hInt53 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanH0) - ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) / (13 : Rat))) = q11EdgeS000G039082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanH0) + ((q11EdgeS000G039082P02AtanDown * q11EdgeS000G039082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G039082P02AtanUp - q11EdgeS000G039082P02AtanDown)) = q11EdgeS000G039082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1719660ea4ad1983 : q11EdgeS000G039082P02AtanShifted.lo = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17f4a4aec64e896d : q11EdgeS000G039082P02AtanShifted.hi = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanShifted_exact : atanS q11EdgeS000G039082P02AtanReduced = q11EdgeS000G039082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G039082P02AtanReduced q11EdgeS000G039082P02AtanRatio q11EdgeS000G039082P02AtanIndex q11EdgeS000G039082P02AtanSeries q11EdgeS000G039082P02AtanShifted
    q11EdgeS000G039082P02AtanIndex_exact q11EdgeS000G039082P02AtanRatio_exact q11EdgeS000G039082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02AtanSeries.lo = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9be88c4e2f8ff243
  have hBridge5 : q11EdgeS000G039082P02AtanSeries.hi = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d99dd5cc76932f0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 507 : Nat) : Int) + (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * 1) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * 1 * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G039082P02AtanSeries.lo) = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 507 : Nat) : Int) + (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * 1) * (((315 * 2 ^ 507 : Nat) : Int) : Int) = (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * 1 * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G039082P02AtanSeries.hi) = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G039082P02AtanShifted.lo = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1719660ea4ad1983
  have hBridge17 : q11EdgeS000G039082P02AtanShifted.hi = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17f4a4aec64e896d
  have hInt18 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G039082P02AtanSeries.lo) = q11EdgeS000G039082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * ((315 * 2 ^ 507 : Nat) : Int) = (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G039082P02AtanSeries.hi) = q11EdgeS000G039082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G039082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c96ed4e908abae85 : q11EdgeS000G039082P02AtanPositive.lo = N3.frac (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72113b82c9771768 : q11EdgeS000G039082P02AtanPositive.hi = N3.frac (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G039082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G039082P02AtanPositive_exact : atanP q11EdgeS000G039082P02AtanMagnitude = q11EdgeS000G039082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G039082P02AtanMagnitude q11EdgeS000G039082P02AtanReduced q11EdgeS000G039082P02AtanShifted q11EdgeS000G039082P02AtanPositive
    q11EdgeS000G039082P02AtanReduced_exact q11EdgeS000G039082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02AtanMagnitude = N3.frac (9529014226837280656301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (1 : Int) * 346996749850000000000 < (9529014226837280656301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9182017476987280656300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G039082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G039082P02AtanShifted.lo = N3.frac (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1719660ea4ad1983
  have hBridge24 : q11EdgeS000G039082P02AtanShifted.hi = N3.frac (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429) (((315 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17f4a4aec64e896d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((315 * 2 ^ 507 : Nat) : Int) - (4804010346767808119732867450598262682051302200483101694241182957242991803261383909772100270659297974229314366041148789697054336373834197382061261956700429 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) = (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047 : Int) * 100000000000000000000 * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P02AtanShifted.hi) = N3.frac (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((315 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt42 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((315 * 2 ^ 507 : Nat) : Int) - (4804010346647770177071700169352166544793580482009323707700964509047165474614342762252239801525683190553501187639988197566149846730474146119736631969588979 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) = (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929 : Int) * 200000000000000000000 * ((315 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P02AtanShifted.lo) = N3.frac (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G039082P02AtanPositive.lo = N3.frac (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c96ed4e908abae85
  have hBridge46 : q11EdgeS000G039082P02AtanPositive.hi = N3.frac (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72113b82c9771768
  have hInt47 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) = (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G039082P02AtanShifted.hi) = q11EdgeS000G039082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) = (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G039082P02AtanShifted.lo) = q11EdgeS000G039082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G039082P02AtanValue_exact : atanI q11EdgeS000G039082P02AtanArgument = q11EdgeS000G039082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G039082P02AtanArgument q11EdgeS000G039082P02AtanMagnitude q11EdgeS000G039082P02AtanPositive q11EdgeS000G039082P02AtanValue
    q11EdgeS000G039082P02AtanMagnitude_exact q11EdgeS000G039082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02AtanArgument = N3.frac (9529014226837280656301) (346996749850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (346996749850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346996749849999999999 rfl
  have hInt7 : (0 : Int) * 346996749850000000000 ≤ (9529014226837280656301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9529014226837280656301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G039082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G039082P02AtanPositive.lo = N3.frac (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c96ed4e908abae85
  have hBridge10 : q11EdgeS000G039082P02AtanPositive.hi = N3.frac (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929) (((6008148193359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72113b82c9771768
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1687088059401 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) ≤ (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1798864568175152513966978598767156514535431549800947016241288972996681430204957368582154619310622700345215395946200669861776982240246824631677127097187033162246596329472 rfl
  have hInt13 : (3862658938540163841680193253928252328370679546858218326677958910649333250871410265334550187217815932639082579570499191273297746789972104145324556000291913326858400099047 : Int) * 1099511627776 < ((1687088059401 : Int)+1) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 718513462799663621419141407338052794420237992444085719811535199245218339979301627482860222199777225198069041310101630841112265347531248639315270829212966837753403670527 rfl
  have hBridge14 : (rdn q11EdgeS000G039082P02AtanPositive.lo) = N3.frac (1687088059401) 1099511627776 := root129_rdn_cert (1687088059401 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1687088059403 : Int)-1) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) < (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1798864666317291323402297842488515389935055253859017835985104273842016359774457655891799487032292597478930722609233855569631326704172903435420999000936274197134551547903 rfl
  have hInt17 : (3862658938542453383750984170901327400435124675515639857890328705202672411603810638551714055978664877759708655868527429001655505219756424243777750216195423329749006619929 : Int) * 1099511627776 ≤ (1687088059403 : Int) * ((6008148193359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 718513364657524811983822163616693919020614288386014900067719898399883410409801340173215354478107328064353714647068445133257920883605169835571398925463725802865448452096 rfl
  have hBridge18 : (rup q11EdgeS000G039082P02AtanPositive.hi) = N3.frac (1687088059403) 1099511627776 := root129_rup_cert (1687088059403 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G039082P02AtanValue.lo = N3.frac (1687088059401) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G039082P02AtanValue.hi = N3.frac (1687088059403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687088059401 : Int) * 1099511627776 = (1687088059401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G039082P02AtanPositive.lo) = q11EdgeS000G039082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687088059403 : Int) * 1099511627776 = (1687088059403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G039082P02AtanPositive.hi) = q11EdgeS000G039082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G039082P02 : EV := ⟨⟨((-78370585707 : Rat) / 137438953472), ((-626964685653 : Rat) / 1099511627776)⟩, ⟨((354398954951 : Rat) / 549755813888), ((708797909903 : Rat) / 1099511627776)⟩, ⟨((1687088059401 : Rat) / 1099511627776), ((1687088059403 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G039082P02AtU_exact : edge q11EdgeS000G039082P02U q11EdgeS000G039082Y = q11EdgeS000G039082P02 := by
  refine q11Edge082_exact q11EdgeS000G039082P02U q11EdgeS000G039082Y q11EdgeS000G039082P02LogArgument q11EdgeS000G039082P02AtanArgument q11EdgeS000G039082P02LogValue q11EdgeS000G039082P02AtanValue q11EdgeS000G039082P02
    q11EdgeS000G039082P02LogArgument_exact q11EdgeS000G039082P02AtanArgument_exact q11EdgeS000G039082P02LogValue_exact q11EdgeS000G039082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G039082P02U = N3.frac (9529014226837280656301) (5004592084224422245000) := rfl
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
  have hInt17 : 0 < (5004592084224422245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004592084224422244999 rfl
  have hInt18 : (0 : Int) * 5004592084224422245000 ≤ (9529014226837280656301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9529014226837280656301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G039082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000918416844884449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000918416844884448 rfl
  have hInt22 : (0 : Int) * 1000918416844884449 ≤ (69399349970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69399349970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G039082P02LogValue.lo = N3.frac (354398954951) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G039082P02LogValue.hi = N3.frac (708797909903) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354398954951 : Int) * (549755813888 : Int) = (354398954951 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) = N3.frac (354398954951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708797909903 : Int) * (1099511627776 : Int) = (708797909903 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) = N3.frac (708797909903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G039082P02AtanValue.lo = N3.frac (1687088059401) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G039082P02AtanValue.hi = N3.frac (1687088059403) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354398954951 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195356858937 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195356858937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9529014226837280656301 : Int) * (-195356858937 : Int) * (2751303594440239496546547138560000 : Int) = (-1861558288120916756825673237212037 : Int) * 5004592084224422245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1861558288120916756825673237212037) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69399349970000000 : Int) * (1687088059401 : Int) * (8597823732625748426707959808 : Int) = (914709489567016777874765625 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.lo) = N3.frac (914709489567016777874765625) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751303594440239496546547138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1861558288120916756825673237212037 : Int) * 8597823732625748426707959808 + (914709489567016777874765625 : Int) * 2751303594440239496546547138560000) * (2751303594440239496546547138560000 : Int) = (-1568851251459471387905748237212037 : Int) * 2751303594440239496546547138560000 * 8597823732625748426707959808 := rfl
  have hBridge57 : ((q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.lo)) = N3.frac (-1568851251459471387905748237212037) (2751303594440239496546547138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708797909903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390713717873 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390713717873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5004592084224422245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9529014226837280656301 : Int) * (-390713717873 : Int) * (5502607188880478993093094277120000 : Int) = (-3723116576232304499424509193767773 : Int) * 5004592084224422245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3723116576232304499424509193767773) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000918416844884449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (69399349970000000 : Int) * (1687088059403 : Int) * (8597823732625748426707959808 : Int) = (914709489568101142718046875 : Int) * 1000918416844884449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.hi) = N3.frac (914709489568101142718046875) (8597823732625748426707959808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8597823732625748426707959808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5502607188880478993093094277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3723116576232304499424509193767773 : Int) * 8597823732625748426707959808 + (914709489568101142718046875 : Int) * 5502607188880478993093094277120000) * (5502607188880478993093094277120000 : Int) = (-3137702502908719768084959193767773 : Int) * 5502607188880478993093094277120000 * 8597823732625748426707959808 := rfl
  have hBridge77 : ((q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.hi)) = N3.frac (-3137702502908719768084959193767773) (5502607188880478993093094277120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751303594440239496546547138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-626964685656 : Int) * 2751303594440239496546547138560000 ≤ (-1568851251459471387905748237212037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1829583820914460335207298564620288 rfl
  have hInt80 : (-1568851251459471387905748237212037 : Int) * 1099511627776 < ((-626964685656 : Int)+1) * 2751303594440239496546547138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921719773525779161339248573939711 rfl
  have hBridge81 : (rdn ((q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.lo))) = N3.frac (-626964685656) 1099511627776 := root129_rdn_cert (-626964685656 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5502607188880478993093094277120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-626964685653 : Int)-1) * 5502607188880478993093094277120000 < (-3137702502908719768084959193767773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3894269130239593210586478676017151 rfl
  have hInt84 : (-3137702502908719768084959193767773 : Int) * 1099511627776 ≤ (-626964685653 : Int) * 5502607188880478993093094277120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1608338058640885782506615601102848 rfl
  have hBridge85 : (rup ((q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.hi))) = N3.frac (-626964685653) 1099511627776 := root129_rup_cert (-626964685653 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G039082P02.g.lo = N3.frac (-78370585707) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-626964685656 : Int) * 137438953472 = (-78370585707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.lo))) = q11EdgeS000G039082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G039082P02.g.hi = N3.frac (-626964685653) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-626964685653 : Int) * 1099511627776 = (-626964685653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G039082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G039082Y * q11EdgeS000G039082P02AtanValue.hi))) = q11EdgeS000G039082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G039082P02.l.lo = N3.frac (354398954951) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354398954951 : Int) * 549755813888 = (354398954951 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.lo) = q11EdgeS000G039082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G039082P02.l.hi = N3.frac (708797909903) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708797909903 : Int) * 1099511627776 = (708797909903 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G039082P02LogValue.hi) = q11EdgeS000G039082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G039082P02.a.lo = N3.frac (1687088059401) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687088059401 : Int) * 1099511627776 = (1687088059401 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G039082P02AtanValue.lo = q11EdgeS000G039082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G039082P02.a.hi = N3.frac (1687088059403) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687088059403 : Int) * 1099511627776 = (1687088059403 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G039082P02AtanValue.hi = q11EdgeS000G039082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G039082P02_exact : edge (q11EdgeS000G039082X - pinnedEdge 2) q11EdgeS000G039082Y = q11EdgeS000G039082P02 := by
  rw [q11EdgeS000G039082P02U_exact]
  exact q11EdgeS000G039082P02AtU_exact

end Li2Lean.P0.Q11Data
end
