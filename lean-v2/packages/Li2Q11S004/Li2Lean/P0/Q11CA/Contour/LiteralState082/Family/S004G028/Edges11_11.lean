/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082F02U : Rat := ((27244558166581763184221 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082F02LogArgument : Rat := ((772534326322973328284753764199886957183376841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082F02AtanArgument : Rat := ((27244558166581763184221 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082F02U_exact : q11EdgeS004G028082X + frequencyEdge 2 = q11EdgeS004G028082F02U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 2 + (5 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (27244558166581763184221 : Int) * 6154378315848907645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G028082X + frequencyEdge 2) = N3.frac (27244558166581763184221) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082F02U = N3.frac (27244558166581763184221) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27244558166581763184221 : Int) * 6154378315848907645000 = (27244558166581763184221 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X + frequencyEdge 2) = q11EdgeS004G028082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082F02LogArgument_exact : q11EdgeS004G028082F02U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082F02LogArgument := by
  have hBridge1 : q11EdgeS004G028082F02U = N3.frac (27244558166581763184221) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27244558166581763184221 : Int) * (27244558166581763184221 : Int) * (37876372454591236829372080539739446025000000 : Int) = (742265949692257045379031264199886957183376841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082F02U * q11EdgeS004G028082F02U) = N3.frac (742265949692257045379031264199886957183376841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02U ^ 2) = (q11EdgeS004G028082F02U * q11EdgeS004G028082F02U) := pow_two q11EdgeS004G028082F02U
  have hBridge8 : (q11EdgeS004G028082F02U ^ 2) = N3.frac (742265949692257045379031264199886957183376841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((742265949692257045379031264199886957183376841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (772534326322973328284753764199886957183376841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082F02U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (772534326322973328284753764199886957183376841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082F02LogArgument = N3.frac (772534326322973328284753764199886957183376841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772534326322973328284753764199886957183376841 : Int) * 37876372454591236829372080539739446025000000 = (772534326322973328284753764199886957183376841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082F02U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082F02AtanArgument_exact : q11EdgeS004G028082F02U / q11EdgeS004G028082Y = q11EdgeS004G028082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G028082F02U = N3.frac (27244558166581763184221) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27244558166581763184221 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (27244558166581763184221 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082F02U / q11EdgeS004G028082Y) = N3.frac (27244558166581763184221) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082F02AtanArgument = N3.frac (27244558166581763184221) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27244558166581763184221 : Int) * 5501670349150000000000 = (27244558166581763184221 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082F02U / q11EdgeS004G028082Y) = q11EdgeS004G028082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082F02LogK : Int := 4
def q11EdgeS004G028082F02LogDown : Rat := ((1401616660337 : Rat) / 1099511627776)
def q11EdgeS004G028082F02LogUp : Rat := ((700808330169 : Rat) / 549755813888)
def q11EdgeS004G028082F02LogY : Rat := ((302105032561 : Rat) / 2501128288113)
theorem q11EdgeS004G028082F02LogK_exact : logRed q11EdgeS004G028082F02LogArgument = q11EdgeS004G028082F02LogK := by
  have hBridge1 : q11EdgeS004G028082F02LogArgument = N3.frac (772534326322973328284753764199886957183376841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13999988336573837598417421678014268106464761 : Int) * 772534326322973328284753764199886957183376841 + (-285546657644970466971267682158820632827810582 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082F02LogArgument.num = (772534326322973328284753764199886957183376841 : Int) ∧ q11EdgeS004G028082F02LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (13999988336573837598417421678014268106464761) (-285546657644970466971267682158820632827810582) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 772534326322973328284753764199886957183376841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (772534326322973328284753764199886957183376841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 772534326322973328284753764199886957183376841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1212043918546919578539906577271662272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (772534326322973328284753764199886957183376841 : Int) * 1 * (1212043918546919578539906577271662272800000000 : Int) = (772534326322973328284753764199886957183376841 : Int) * 37876372454591236829372080539739446025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082F02LogArgument / pow2z (5 : Int)) = N3.frac (772534326322973328284753764199886957183376841) (1212043918546919578539906577271662272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1212043918546919578539906577271662272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212043918546919578539906577271662272799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (772534326322973328284753764199886957183376841 : Int) * 3 ≤ (4 : Int) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2530572695218758329305365016486988219649869477 rfl
  have hBridge42 : (q11EdgeS004G028082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1212043918546919578539906577271662272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212043918546919578539906577271662272799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (772534326322973328284753764199886957183376841 : Int) * 3 < (2 : Int) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106484858124919172225551861943663674049869476 rfl
  have hBridge46 : (q11EdgeS004G028082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G028082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 772534326322973328284753764199886957183376841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G028082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G028082F02LogDown_exact : rdn (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK) = q11EdgeS004G028082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogArgument = N3.frac (772534326322973328284753764199886957183376841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606021959273459789269953288635831136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (772534326322973328284753764199886957183376841 : Int) * 1 * (606021959273459789269953288635831136400000000 : Int) = (772534326322973328284753764199886957183376841 : Int) * 37876372454591236829372080539739446025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK) = N3.frac (772534326322973328284753764199886957183376841) (606021959273459789269953288635831136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606021959273459789269953288635831136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1401616660337 : Int) * 606021959273459789269953288635831136400000000 ≤ (772534326322973328284753764199886957183376841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455832130590317561017130532638769609530735616 rfl
  have hInt18 : (772534326322973328284753764199886957183376841 : Int) * 1099511627776 < ((1401616660337 : Int)+1) * 606021959273459789269953288635831136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150189828683142228252822755997061526869264383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK)) = N3.frac (1401616660337) 1099511627776 := root129_rdn_cert (1401616660337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F02LogDown = N3.frac (1401616660337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1401616660337 : Int) * 1099511627776 = (1401616660337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK)) = q11EdgeS004G028082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F02LogUp_exact : rup (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK) = q11EdgeS004G028082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogArgument = N3.frac (772534326322973328284753764199886957183376841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606021959273459789269953288635831136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (772534326322973328284753764199886957183376841 : Int) * 1 * (606021959273459789269953288635831136400000000 : Int) = (772534326322973328284753764199886957183376841 : Int) * 37876372454591236829372080539739446025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK) = N3.frac (772534326322973328284753764199886957183376841) (606021959273459789269953288635831136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606021959273459789269953288635831136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1401616660338 : Int)-1) * 606021959273459789269953288635831136400000000 < (772534326322973328284753764199886957183376841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455832130590317561017130532638769609530735615 rfl
  have hInt18 : (772534326322973328284753764199886957183376841 : Int) * 1099511627776 ≤ (1401616660338 : Int) * 606021959273459789269953288635831136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150189828683142228252822755997061526869264384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK)) = N3.frac (1401616660338) 1099511627776 := root129_rup_cert (1401616660338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F02LogUp = N3.frac (700808330169) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1401616660338 : Int) * 549755813888 = (700808330169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082F02LogArgument / pow2z q11EdgeS004G028082F02LogK)) = q11EdgeS004G028082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F02LogY_exact : logCoordinate q11EdgeS004G028082F02LogDown = q11EdgeS004G028082F02LogY := by
  have hBridge1 : q11EdgeS004G028082F02LogDown = N3.frac (1401616660337) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1401616660337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (302105032561 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082F02LogDown - (1 : Rat)) = N3.frac (302105032561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1401616660337 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2501128288113 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082F02LogDown + (1 : Rat)) = N3.frac (2501128288113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302105032561 : Int) * 1099511627776 * (2501128288113 : Int) = (302105032561 : Int) * 1099511627776 * (2501128288113 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082F02LogDown - (1 : Rat)) / (q11EdgeS004G028082F02LogDown + (1 : Rat))) = N3.frac (302105032561) (2501128288113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082F02LogDown = ((q11EdgeS004G028082F02LogDown - (1 : Rat)) / (q11EdgeS004G028082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082F02LogDown = N3.frac (302105032561) (2501128288113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt23 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302105032561 : Int) * 2501128288113 = (302105032561 : Int) * 2501128288113 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082F02LogDown = q11EdgeS004G028082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082F02LogH0 : Rat := ((6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444 : Rat) / 6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095)
def q11EdgeS004G028082F02LogH1 : Rat := ((349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669 : Rat) / 1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255)
def q11EdgeS004G028082F02LogH2 : Rat := ((33595208261595703471935245224649292394900352760778947381857505145730732704 : Rat) / 166223904599988911932949757710429497277222840281430447332620732120060161895)
def q11EdgeS004G028082F02LogH3 : Rat := ((767913070684636294370506360400274421082514499265 : Rat) / 5314366955089579484834918551616755329852269929691)
def q11EdgeS004G028082F02LogH4 : Rat := ((859672554393553964692308 : Rat) / 7645785538843302812012051)
def q11EdgeS004G028082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F02LogP1 : Rat := ((91267450698682870218721 : Rat) / 6255642713599065937100769)
def q11EdgeS004G028082F02LogP2 : Rat := ((8329747557036508335244968999970132066378875841 : Rat) / 39133065760205085297420763880087016519821260391361)
def q11EdgeS004G028082F02LogP3 : Rat := ((760234824494303604009200499826783263414907382933766185653997772819361 : Rat) / 244802477683620033937616915900814350535546364778106658798950532758634056609)
def q11EdgeS004G028082F02LogP4 : Rat := ((69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281 : Rat) / 1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321)
def q11EdgeS004G028082F02LogP5 : Rat := ((6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601 : Rat) / 9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849)
def q11EdgeS004G028082F02LogP6 : Rat := ((577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321 : Rat) / 59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881)
theorem q11EdgeS004G028082F02LogH6_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 6 0 = q11EdgeS004G028082F02LogH6 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082F02LogH5_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 5 1 = q11EdgeS004G028082F02LogH5 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91267450698682870218721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6255642713599065937100769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH6)) = q11EdgeS004G028082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 5 0 q11EdgeS004G028082F02LogH6 q11EdgeS004G028082F02LogH5 q11EdgeS004G028082F02LogH6_exact hBridge32
theorem q11EdgeS004G028082F02LogH4_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 4 2 = q11EdgeS004G028082F02LogH4 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH4 = N3.frac (859672554393553964692308) (7645785538843302812012051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68812069849589725308108459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91267450698682870218721 : Int) * (1 : Int) * (68812069849589725308108459 : Int) = (91267450698682870218721 : Int) * 6255642713599065937100769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH5) = N3.frac (91267450698682870218721) (68812069849589725308108459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68812069849589725308108459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7645785538843302812012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68812069849589725308108459 + (91267450698682870218721 : Int) * 9) * (7645785538843302812012051 : Int) = (859672554393553964692308 : Int) * 9 * 68812069849589725308108459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH5)) = N3.frac (859672554393553964692308) (7645785538843302812012051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7645785538843302812012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7645785538843302812012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (859672554393553964692308 : Int) * 7645785538843302812012051 = (859672554393553964692308 : Int) * 7645785538843302812012051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH5)) = q11EdgeS004G028082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 4 1 q11EdgeS004G028082F02LogH5 q11EdgeS004G028082F02LogH4 q11EdgeS004G028082F02LogH5_exact hBridge32
theorem q11EdgeS004G028082F02LogH3_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 3 3 = q11EdgeS004G028082F02LogH3 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH3 = N3.frac (767913070684636294370506360400274421082514499265) (5314366955089579484834918551616755329852269929691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F02LogH4 = N3.frac (859672554393553964692308) (7645785538843302812012051) := rfl
  have hInt19 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7645785538843302812012051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5314366955089579484834918551616755329852269929691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91267450698682870218721 : Int) * (859672554393553964692308 : Int) * (5314366955089579484834918551616755329852269929691 : Int) = (8717791386124939394089424455023659675047366452 : Int) * 6255642713599065937100769 * 7645785538843302812012051 := rfl
  have hBridge23 : ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH4) = N3.frac (8717791386124939394089424455023659675047366452) (5314366955089579484834918551616755329852269929691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5314366955089579484834918551616755329852269929691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5314366955089579484834918551616755329852269929691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5314366955089579484834918551616755329852269929691 + (8717791386124939394089424455023659675047366452 : Int) * 7) * (5314366955089579484834918551616755329852269929691 : Int) = (767913070684636294370506360400274421082514499265 : Int) * 7 * 5314366955089579484834918551616755329852269929691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH4)) = N3.frac (767913070684636294370506360400274421082514499265) (5314366955089579484834918551616755329852269929691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5314366955089579484834918551616755329852269929691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5314366955089579484834918551616755329852269929691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (767913070684636294370506360400274421082514499265 : Int) * 5314366955089579484834918551616755329852269929691 = (767913070684636294370506360400274421082514499265 : Int) * 5314366955089579484834918551616755329852269929691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH4)) = q11EdgeS004G028082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 3 2 q11EdgeS004G028082F02LogH4 q11EdgeS004G028082F02LogH3 q11EdgeS004G028082F02LogH4_exact hBridge32
theorem q11EdgeS004G028082F02LogH2_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 2 4 = q11EdgeS004G028082F02LogH2 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH2 = N3.frac (33595208261595703471935245224649292394900352760778947381857505145730732704) (166223904599988911932949757710429497277222840281430447332620732120060161895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F02LogH3 = N3.frac (767913070684636294370506360400274421082514499265) (5314366955089579484834918551616755329852269929691) := rfl
  have hInt19 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5314366955089579484834918551616755329852269929691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33244780919997782386589951542085899455444568056286089466524146424012032379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91267450698682870218721 : Int) * (767913070684636294370506360400274421082514499265 : Int) * (33244780919997782386589951542085899455444568056286089466524146424012032379 : Int) = (70085468319584217069058736512678587891156940898571583066671744343740065 : Int) * 6255642713599065937100769 * 5314366955089579484834918551616755329852269929691 := rfl
  have hBridge23 : ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH3) = N3.frac (70085468319584217069058736512678587891156940898571583066671744343740065) (33244780919997782386589951542085899455444568056286089466524146424012032379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33244780919997782386589951542085899455444568056286089466524146424012032379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166223904599988911932949757710429497277222840281430447332620732120060161895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33244780919997782386589951542085899455444568056286089466524146424012032379 + (70085468319584217069058736512678587891156940898571583066671744343740065 : Int) * 5) * (166223904599988911932949757710429497277222840281430447332620732120060161895 : Int) = (33595208261595703471935245224649292394900352760778947381857505145730732704 : Int) * 5 * 33244780919997782386589951542085899455444568056286089466524146424012032379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH3)) = N3.frac (33595208261595703471935245224649292394900352760778947381857505145730732704) (166223904599988911932949757710429497277222840281430447332620732120060161895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166223904599988911932949757710429497277222840281430447332620732120060161895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166223904599988911932949757710429497277222840281430447332620732120060161895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33595208261595703471935245224649292394900352760778947381857505145730732704 : Int) * 166223904599988911932949757710429497277222840281430447332620732120060161895 = (33595208261595703471935245224649292394900352760778947381857505145730732704 : Int) * 166223904599988911932949757710429497277222840281430447332620732120060161895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH3)) = q11EdgeS004G028082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 2 3 q11EdgeS004G028082F02LogH3 q11EdgeS004G028082F02LogH2 q11EdgeS004G028082F02LogH3_exact hBridge32
theorem q11EdgeS004G028082F02LogH1_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 1 5 = q11EdgeS004G028082F02LogH1 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH1 = N3.frac (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669) (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F02LogH2 = N3.frac (33595208261595703471935245224649292394900352760778947381857505145730732704) (166223904599988911932949757710429497277222840281430447332620732120060161895) := rfl
  have hInt19 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166223904599988911932949757710429497277222840281430447332620732120060161895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91267450698682870218721 : Int) * (33595208261595703471935245224649292394900352760778947381857505145730732704 : Int) * (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) = (3066149013727169320647050824403573507983859325295424254044769206538242137091856755812952067751584 : Int) * 6255642713599065937100769 * 166223904599988911932949757710429497277222840281430447332620732120060161895 := rfl
  have hBridge23 : ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH2) = N3.frac (3066149013727169320647050824403573507983859325295424254044769206538242137091856755812952067751584) (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 + (3066149013727169320647050824403573507983859325295424254044769206538242137091856755812952067751584 : Int) * 3) * (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) = (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669 : Int) * 3 * 1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH2)) = N3.frac (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669) (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669 : Int) * 1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 = (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669 : Int) * 1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH2)) = q11EdgeS004G028082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 1 4 q11EdgeS004G028082F02LogH2 q11EdgeS004G028082F02LogH1 q11EdgeS004G028082F02LogH2_exact hBridge32
theorem q11EdgeS004G028082F02LogH0_exact : hsum (q11EdgeS004G028082F02LogY ^ 2) 0 6 = q11EdgeS004G028082F02LogH0 := by
  have hBridge1 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt2 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge6 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge8 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F02LogH0 = N3.frac (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444) (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F02LogH1 = N3.frac (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669) (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255) := rfl
  have hInt19 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91267450698682870218721 : Int) * (349678601559362801317946077749644626569918938417706746472299473574386391197241095779815023090750669 : Int) * (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) = (31914274528203515492709708561439542847666081459520371527359117162764440230883897297323989379621750257642919536772107074349 : Int) * 6255642713599065937100769 * 1039837357636906895991897080775723159185805237277233966654764113103544447180447717072006213068997255 := rfl
  have hBridge23 : ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH1) = N3.frac (31914274528203515492709708561439542847666081459520371527359117162764440230883897297323989379621750257642919536772107074349) (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 + (31914274528203515492709708561439542847666081459520371527359117162764440230883897297323989379621750257642919536772107074349 : Int) * 1) * (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) = (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444 : Int) * 1 * 6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH1)) = N3.frac (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444) (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444 : Int) * 6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 = (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444 : Int) * 6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F02LogY ^ 2) * q11EdgeS004G028082F02LogH1)) = q11EdgeS004G028082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 0 5 q11EdgeS004G028082F02LogH1 q11EdgeS004G028082F02LogH0 q11EdgeS004G028082F02LogH1_exact hBridge32
theorem q11EdgeS004G028082F02LogP0_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F02LogP0 := by
  have hBridge1 : q11EdgeS004G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082F02LogP1_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F02LogP1 := by
  have hBridge1 : q11EdgeS004G028082F02LogP1 = N3.frac (91267450698682870218721) (6255642713599065937100769) := rfl
  have hBridge2 : q11EdgeS004G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt4 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge8 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge10 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (91267450698682870218721 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 1 * 6255642713599065937100769 := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogP0 * (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91267450698682870218721 : Int) * 6255642713599065937100769 = (91267450698682870218721 : Int) * 6255642713599065937100769 := rfl
  have hBridge19 : (q11EdgeS004G028082F02LogP0 * (q11EdgeS004G028082F02LogY ^ 2)) = q11EdgeS004G028082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 0 q11EdgeS004G028082F02LogP0 q11EdgeS004G028082F02LogP1 q11EdgeS004G028082F02LogP0_exact hBridge19
theorem q11EdgeS004G028082F02LogP2_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F02LogP2 := by
  have hBridge1 : q11EdgeS004G028082F02LogP2 = N3.frac (8329747557036508335244968999970132066378875841) (39133065760205085297420763880087016519821260391361) := rfl
  have hBridge2 : q11EdgeS004G028082F02LogP1 = N3.frac (91267450698682870218721) (6255642713599065937100769) := rfl
  have hBridge3 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt4 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge8 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge10 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge9.trans hBridge8
  have hInt11 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39133065760205085297420763880087016519821260391361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91267450698682870218721 : Int) * (91267450698682870218721 : Int) * (39133065760205085297420763880087016519821260391361 : Int) = (8329747557036508335244968999970132066378875841 : Int) * 6255642713599065937100769 * 6255642713599065937100769 := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogP1 * (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (8329747557036508335244968999970132066378875841) (39133065760205085297420763880087016519821260391361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39133065760205085297420763880087016519821260391361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39133065760205085297420763880087016519821260391361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8329747557036508335244968999970132066378875841 : Int) * 39133065760205085297420763880087016519821260391361 = (8329747557036508335244968999970132066378875841 : Int) * 39133065760205085297420763880087016519821260391361 := rfl
  have hBridge19 : (q11EdgeS004G028082F02LogP1 * (q11EdgeS004G028082F02LogY ^ 2)) = q11EdgeS004G028082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 1 q11EdgeS004G028082F02LogP1 q11EdgeS004G028082F02LogP2 q11EdgeS004G028082F02LogP1_exact hBridge19
theorem q11EdgeS004G028082F02LogP3_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F02LogP3 := by
  have hBridge1 : q11EdgeS004G028082F02LogP3 = N3.frac (760234824494303604009200499826783263414907382933766185653997772819361) (244802477683620033937616915900814350535546364778106658798950532758634056609) := rfl
  have hBridge2 : q11EdgeS004G028082F02LogP2 = N3.frac (8329747557036508335244968999970132066378875841) (39133065760205085297420763880087016519821260391361) := rfl
  have hBridge3 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt4 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge8 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge10 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge9.trans hBridge8
  have hInt11 : (39133065760205085297420763880087016519821260391361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244802477683620033937616915900814350535546364778106658798950532758634056609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8329747557036508335244968999970132066378875841 : Int) * (91267450698682870218721 : Int) * (244802477683620033937616915900814350535546364778106658798950532758634056609 : Int) = (760234824494303604009200499826783263414907382933766185653997772819361 : Int) * 39133065760205085297420763880087016519821260391361 * 6255642713599065937100769 := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogP2 * (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (760234824494303604009200499826783263414907382933766185653997772819361) (244802477683620033937616915900814350535546364778106658798950532758634056609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244802477683620033937616915900814350535546364778106658798950532758634056609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244802477683620033937616915900814350535546364778106658798950532758634056609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (760234824494303604009200499826783263414907382933766185653997772819361 : Int) * 244802477683620033937616915900814350535546364778106658798950532758634056609 = (760234824494303604009200499826783263414907382933766185653997772819361 : Int) * 244802477683620033937616915900814350535546364778106658798950532758634056609 := rfl
  have hBridge19 : (q11EdgeS004G028082F02LogP2 * (q11EdgeS004G028082F02LogY ^ 2)) = q11EdgeS004G028082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 2 q11EdgeS004G028082F02LogP2 q11EdgeS004G028082F02LogP3 q11EdgeS004G028082F02LogP2_exact hBridge19
theorem q11EdgeS004G028082F02LogP4_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F02LogP4 := by
  have hBridge1 : q11EdgeS004G028082F02LogP4 = N3.frac (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281) (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321) := rfl
  have hBridge2 : q11EdgeS004G028082F02LogP3 = N3.frac (760234824494303604009200499826783263414907382933766185653997772819361) (244802477683620033937616915900814350535546364778106658798950532758634056609) := rfl
  have hBridge3 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt4 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge8 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge10 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge9.trans hBridge8
  have hInt11 : (244802477683620033937616915900814350535546364778106658798950532758634056609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (760234824494303604009200499826783263414907382933766185653997772819361 : Int) * (91267450698682870218721 : Int) * (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 : Int) = (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281 : Int) * 244802477683620033937616915900814350535546364778106658798950532758634056609 * 6255642713599065937100769 := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogP3 * (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281) (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281 : Int) * 1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 = (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281 : Int) * 1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 := rfl
  have hBridge19 : (q11EdgeS004G028082F02LogP3 * (q11EdgeS004G028082F02LogY ^ 2)) = q11EdgeS004G028082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 3 q11EdgeS004G028082F02LogP3 q11EdgeS004G028082F02LogP4 q11EdgeS004G028082F02LogP3_exact hBridge19
theorem q11EdgeS004G028082F02LogP5_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F02LogP5 := by
  have hBridge1 : q11EdgeS004G028082F02LogP5 = N3.frac (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601) (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849) := rfl
  have hBridge2 : q11EdgeS004G028082F02LogP4 = N3.frac (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281) (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321) := rfl
  have hBridge3 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt4 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge8 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge10 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge9.trans hBridge8
  have hInt11 : (1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69384694363955678681635167906626240351464664699845711910591695235246653878917181914893457281 : Int) * (91267450698682870218721 : Int) * (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 : Int) = (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601 : Int) * 1531396835792535610460793882596974107164549531262835478164288966570674549483932092415136422883432321 * 6255642713599065937100769 := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogP4 * (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601) (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601 : Int) * 9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 = (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601 : Int) * 9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 := rfl
  have hBridge19 : (q11EdgeS004G028082F02LogP4 * (q11EdgeS004G028082F02LogY ^ 2)) = q11EdgeS004G028082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 4 q11EdgeS004G028082F02LogP4 q11EdgeS004G028082F02LogP5 q11EdgeS004G028082F02LogP4_exact hBridge19
theorem q11EdgeS004G028082F02LogP6_exact : (q11EdgeS004G028082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F02LogP6 := by
  have hBridge1 : q11EdgeS004G028082F02LogP6 = N3.frac (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321) (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881) := rfl
  have hBridge2 : q11EdgeS004G028082F02LogP5 = N3.frac (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601) (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849) := rfl
  have hBridge3 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hInt4 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge8 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge10 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge9.trans hBridge8
  have hInt11 : (9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6332564172105504113749471475221040462824722898036272071502925497998455200485363418125315403381304872918888339957601 : Int) * (91267450698682870218721 : Int) * (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 : Int) = (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321 : Int) * 9579871457454240651879279634695279099305943392800606208630050711273298322970277765084595683775620494470399380353490368554849 * 6255642713599065937100769 := rfl
  have hBridge15 : (q11EdgeS004G028082F02LogP5 * (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321) (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321 : Int) * 59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 = (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321 : Int) * 59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 := rfl
  have hBridge19 : (q11EdgeS004G028082F02LogP5 * (q11EdgeS004G028082F02LogY ^ 2)) = q11EdgeS004G028082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02LogY ^ 2) 5 q11EdgeS004G028082F02LogP5 q11EdgeS004G028082F02LogP6 q11EdgeS004G028082F02LogP5_exact hBridge19
def q11EdgeS004G028082F02LogPositive : QI := ⟨((1657705612619 : Rat) / 549755813888), ((3315411225245 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082F02LogPositive_exact : logPos q11EdgeS004G028082F02LogArgument q11EdgeS004G028082F02LogK = q11EdgeS004G028082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082F02LogArgument q11EdgeS004G028082F02LogK q11EdgeS004G028082F02LogDown q11EdgeS004G028082F02LogUp q11EdgeS004G028082F02LogY q11EdgeS004G028082F02LogH0 q11EdgeS004G028082F02LogP6 q11EdgeS004G028082F02LogPositive
    q11EdgeS004G028082F02LogDown_exact q11EdgeS004G028082F02LogUp_exact q11EdgeS004G028082F02LogY_exact q11EdgeS004G028082F02LogH0_exact q11EdgeS004G028082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F02LogDown = N3.frac (1401616660337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F02LogUp = N3.frac (700808330169) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082F02LogY = N3.frac (302105032561) (2501128288113) := rfl
  have hBridge7 : q11EdgeS004G028082F02LogH0 = N3.frac (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444) (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095) := rfl
  have hBridge8 : q11EdgeS004G028082F02LogP6 = N3.frac (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321) (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1401616660337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401616660336 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2501128288113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501128288112 rfl
  have hInt15 : (0 : Int) * 2501128288113 ≤ (302105032561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302105032561 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G028082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302105032561 : Int) * (6536765264157626180349010695082925351018368385213018414424307130990312684223047811860938342560598629219025214838524826463444 : Int) * (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) = (1974789682971953423450803934382164405764536535523871919010747897877692905642775170188908579983283020995865578529472563055945624096200084 : Int) * 2501128288113 * 6504850989629422664856300986521485808170702303753498042896948013827548243992163914563614353180976878961382295301752719389095 := rfl
  have hBridge21 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0) = N3.frac (1974789682971953423450803934382164405764536535523871919010747897877692905642775170188908579983283020995865578529472563055945624096200084) (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1974789682971953423450803934382164405764536535523871919010747897877692905642775170188908579983283020995865578529472563055945624096200084 : Int) * (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) = (3949579365943906846901607868764328811529073071047743838021495795755385811285550340377817159966566041991731157058945126111891248192400168 : Int) * 1 * 16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) = N3.frac (3949579365943906846901607868764328811529073071047743838021495795755385811285550340377817159966566041991731157058945126111891248192400168) (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (149888249035681275804645900295861829773918956931081249760990538432694969122299001049849033011453412196258115598185698489499745414590065283024672317001550559141553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302105032561 : Int) * (577956988373884603037336525669537705942800841344707451896475829742199774176469184384840543186497631289325898921579917068254521598736448321 : Int) * (149888249035681275804645900295861829773918956931081249760990538432694969122299001049849033011453412196258115598185698489499745414590065283024672317001550559141553 : Int) = (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * 2501128288113 * 59928253080039284736841719780108582514567396355374448498834149267087378708308035119792393888960273790964218089642726013328796261682963823027416578881 := rfl
  have hBridge31 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) = N3.frac (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081) (149888249035681275804645900295861829773918956931081249760990538432694969122299001049849033011453412196258115598185698489499745414590065283024672317001550559141553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2501128288113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (302105032561 : Int) * (302105032561 : Int) * (6255642713599065937100769 : Int) = (91267450698682870218721 : Int) * 2501128288113 * 2501128288113 := rfl
  have hBridge36 : (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) = N3.frac (91267450698682870218721) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G028082F02LogY ^ 2) = (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogY) := pow_two q11EdgeS004G028082F02LogY
  have hBridge38 : (q11EdgeS004G028082F02LogY ^ 2) = N3.frac (91267450698682870218721) (6255642713599065937100769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6255642713599065937100769 - (91267450698682870218721 : Int) * 1) * (6255642713599065937100769 : Int) = (6164375262900383066882048 : Int) * 1 * 6255642713599065937100769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2)) = N3.frac (6164375262900383066882048) (6255642713599065937100769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (149888249035681275804645900295861829773918956931081249760990538432694969122299001049849033011453412196258115598185698489499745414590065283024672317001550559141553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6255642713599065937100769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (147701436424174974108772630743318817034857655004806252081965006920705193596203622369301604846602592167661352889827546156990643880970220571808430625361747536510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6164375262900383066882048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * 6255642713599065937100769 * (147701436424174974108772630743318817034857655004806252081965006920705193596203622369301604846602592167661352889827546156990643880970220571808430625361747536510976 : Int) = (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * 149888249035681275804645900295861829773918956931081249760990538432694969122299001049849033011453412196258115598185698489499745414590065283024672317001550559141553 * (6164375262900383066882048 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))) = N3.frac (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081) (147701436424174974108772630743318817034857655004806252081965006920705193596203622369301604846602592167661352889827546156990643880970220571808430625361747536510976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (147701436424174974108772630743318817034857655004806252081965006920705193596203622369301604846602592167661352889827546156990643880970220571808430625361747536510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * (73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 : Int) = (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * 1 * 147701436424174974108772630743318817034857655004806252081965006920705193596203622369301604846602592167661352889827546156990643880970220571808430625361747536510976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2)))) = N3.frac (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081) (73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G028082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G028082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G028082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G028082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((700808330169 : Int) * 1099511627776 - (1401616660337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G028082F02LogUp - q11EdgeS004G028082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1401616660337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1401616660337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1401616660337 : Int) = (1 : Int) * 1099511627776 * (1401616660337 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G028082F02LogUp - q11EdgeS004G028082F02LogDown) / q11EdgeS004G028082F02LogDown) = N3.frac (1) (1401616660337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3949579365943906846901607868764328811529073071047743838021495795755385811285550340377817159966566041991731157058945126111891248192400168 : Int) * 73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 - (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * 16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735) * (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) = (986040918352995956364015308524038730095619577660353198888406883543537564608122079044155406772636160043977655312039371180505778322460684366042144011052767558150137 : Int) * 16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 * 73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) = N3.frac (986040918352995956364015308524038730095619577660353198888406883543537564608122079044155406772636160043977655312039371180505778322460684366042144011052767558150137) (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G028082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((986040918352995956364015308524038730095619577660353198888406883543537564608122079044155406772636160043977655312039371180505778322460684366042144011052767558150137 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840) * (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 : Int) = (1168032902029113221917846703549933656174698938870098726181073785499273194542302874659406178913490902148655860143251668272312104931467248748535570249496307640176612986265864916137 : Int) * 4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogK : Rat) * L2.lo)) = N3.frac (1168032902029113221917846703549933656174698938870098726181073785499273194542302874659406178913490902148655860143251668272312104931467248748535570249496307640176612986265864916137) (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3949579365943906846901607868764328811529073071047743838021495795755385811285550340377817159966566041991731157058945126111891248192400168 : Int) * 73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 + (174603714791549906442651110586110300979667091377981039780204171745416755013349069908595365054149793596211173105444495631468711907021752496473198780081 : Int) * 16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735) * (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) = (986040918372202364991085798232730352260091710768116578939984797919360023500117922095623804462581650199934132607622600222104672841922242675814536785664819423959047 : Int) * 16269466820121991826008562613559956886083212961067931894366339425096851192296040168618985556609452477353715705684219421814089640510327735 * 73850718212087487054386315371659408517428827502403126040982503460352596798101811184650802423301296083830676444913773078495321940485110285904215312680873768255488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) = N3.frac (986040918372202364991085798232730352260091710768116578939984797919360023500117922095623804462581650199934132607622600222104672841922242675814536785664819423959047) (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1401616660337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((986040918372202364991085798232730352260091710768116578939984797919360023500117922095623804462581650199934132607622600222104672841922242675814536785664819423959047 : Int) * 1401616660337 + (1 : Int) * 4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840) * (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) = (986040918375100296798409070752138978942939901425566915796762319678783183365664745682328545876283379656306382390821694778766237248357234324499769222983171869071367 : Int) * 4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 * 1401616660337 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogUp - q11EdgeS004G028082F02LogDown) / q11EdgeS004G028082F02LogDown)) = N3.frac (986040918375100296798409070752138978942939901425566915796762319678783183365664745682328545876283379656306382390821694778766237248357234324499769222983171869071367) (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G028082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((986040918375100296798409070752138978942939901425566915796762319678783183365664745682328545876283379656306382390821694778766237248357234324499769222983171869071367 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840) * (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 : Int) = (1168032902031221256094734303517390425736398359145498772222771266481650657547994290198141636371913526552890927855263826545694597735401115252797216142482331407058570743146605294423 : Int) * 4061789501664811787991247345441267468458585512632171932254037690319392823895599615155794133281571284610687204470257519317242706726681065724731842197448057254051840 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogUp - q11EdgeS004G028082F02LogDown) / q11EdgeS004G028082F02LogDown)) + ((q11EdgeS004G028082F02LogK : Rat) * L2.hi)) = N3.frac (1168032902031221256094734303517390425736398359145498772222771266481650657547994290198141636371913526552890927855263826545694597735401115252797216142482331407058570743146605294423) (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3315411225238 : Int) * 387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 ≤ (1168032902029113221917846703549933656174698938870098726181073785499273194542302874659406178913490902148655860143251668272312104931467248748535570249496307640176612986265864916137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352089865883372253188210793498554449019923732521754192149276866254369500796311316688569821564157092098740332353730888508095845976309068443412875699646773263561465846322599821312 rfl
  have hInt114 : (1168032902029113221917846703549933656174698938870098726181073785499273194542302874659406178913490902148655860143251668272312104931467248748535570249496307640176612986265864916137 : Int) * 1099511627776 < ((3315411225238 : Int)+1) * 387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35272566755254969635051168003641621504157069693075437010081891748807457659308458621545433150958577591457345684890777381381188280309532947877010984527579120438534153677400178687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogK : Rat) * L2.lo))) = N3.frac (3315411225238) 1099511627776 := root129_rdn_cert (3315411225238 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3315411225245 : Int)-1) * 387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 < (1168032902031221256094734303517390425736398359145498772222771266481650657547994290198141636371913526552890927855263826545694597735401115252797216142482331407058570743146605294423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345723359288734273856956352180037677716081752124919302285772238080297601407235475586137893319824602133622395591731169485165616790802576897641648736805192273173983479612464693247 rfl
  have hInt118 : (1168032902031221256094734303517390425736398359145498772222771266481650657547994290198141636371913526552890927855263826545694597735401115252797216142482331407058570743146605294423 : Int) * 1099511627776 ≤ (3315411225245 : Int) * 387362432638627222823261961502196070524080802214829629159358758003176958455619775310115254715115669690197678038621665889477034256618601391289886684174352384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41639073349892948966305609322158392807999050089910326873586519922879357048384299723977361395291067556575282446890496404311417465816024493648237947369160110826016520387535306752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogUp - q11EdgeS004G028082F02LogDown) / q11EdgeS004G028082F02LogDown)) + ((q11EdgeS004G028082F02LogK : Rat) * L2.hi))) = N3.frac (3315411225245) 1099511627776 := root129_rup_cert (3315411225245 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G028082F02LogPositive.lo = N3.frac (1657705612619) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G028082F02LogPositive.hi = N3.frac (3315411225245) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3315411225238 : Int) * 549755813888 = (1657705612619 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogK : Rat) * L2.lo))) = q11EdgeS004G028082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3315411225245 : Int) * 1099511627776 = (3315411225245 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F02LogY * q11EdgeS004G028082F02LogP6) / ((1 : Rat) - (q11EdgeS004G028082F02LogY ^ 2))))) + ((q11EdgeS004G028082F02LogUp - q11EdgeS004G028082F02LogDown) / q11EdgeS004G028082F02LogDown)) + ((q11EdgeS004G028082F02LogK : Rat) * L2.hi))) = q11EdgeS004G028082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G028082F02LogValue : QI := ⟨((1657705612619 : Rat) / 549755813888), ((3315411225245 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082F02LogValue_exact : logI q11EdgeS004G028082F02LogArgument = q11EdgeS004G028082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082F02LogArgument q11EdgeS004G028082F02LogK q11EdgeS004G028082F02LogPositive q11EdgeS004G028082F02LogValue q11EdgeS004G028082F02LogK_exact q11EdgeS004G028082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F02LogArgument = N3.frac (772534326322973328284753764199886957183376841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (772534326322973328284753764199886957183376841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772534326322973328284753764199886957183376840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F02LogPositive.lo = N3.frac (1657705612619) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G028082F02LogPositive.hi = N3.frac (3315411225245) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082F02LogValue.lo = N3.frac (1657705612619) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G028082F02LogValue.hi = N3.frac (3315411225245) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1657705612619 : Int) * 549755813888 = (1657705612619 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G028082F02LogPositive.lo = q11EdgeS004G028082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3315411225245 : Int) * 1099511627776 = (3315411225245 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082F02LogPositive.hi = q11EdgeS004G028082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082F02AtanMagnitude : Rat := ((27244558166581763184221 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082F02AtanReduced : Rat := ((5501670349150000000000 : Rat) / 27244558166581763184221)
def q11EdgeS004G028082F02AtanRatio : Rat := ((-5237876769981763184221 : Rat) / 114479903015477052736884)
def q11EdgeS004G028082F02AtanDown : Rat := ((-50306702415 : Rat) / 1099511627776)
def q11EdgeS004G028082F02AtanUp : Rat := ((-25153351207 : Rat) / 549755813888)
def q11EdgeS004G028082F02AtanIndex : Nat := 1
theorem q11EdgeS004G028082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082F02AtanArgument = q11EdgeS004G028082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082F02AtanArgument = N3.frac (27244558166581763184221) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (27244558166581763184221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27244558166581763184221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082F02AtanMagnitude = N3.frac (27244558166581763184221) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27244558166581763184221 : Int) * 5501670349150000000000 = (27244558166581763184221 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082F02AtanArgument = q11EdgeS004G028082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082F02AtanMagnitude = q11EdgeS004G028082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G028082F02AtanMagnitude = N3.frac (27244558166581763184221) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (27244558166581763184221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21742887817431763184220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (27244558166581763184221 : Int) = (5501670349150000000000 : Int) * 1 * (27244558166581763184221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082F02AtanMagnitude) = N3.frac (5501670349150000000000) (27244558166581763184221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082F02AtanReduced = N3.frac (5501670349150000000000) (27244558166581763184221) := rfl
  have hInt14 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 27244558166581763184221 = (5501670349150000000000 : Int) * 27244558166581763184221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082F02AtanMagnitude) = q11EdgeS004G028082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082F02AtanIndex_exact : atIdx q11EdgeS004G028082F02AtanReduced = q11EdgeS004G028082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G028082F02AtanReduced = N3.frac (5501670349150000000000) (27244558166581763184221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27244558166581763184221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27244558166581763184220 rfl
  have hInt12 : (1 : Int) * 27244558166581763184221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16768804626618236815779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27244558166581763184221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27244558166581763184220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5501670349150000000000 : Int) * 8 < (3 : Int) * 27244558166581763184221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37720311706545289552662 rfl
  have hBridge25 : q11EdgeS004G028082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G028082F02AtanIndex]
theorem q11EdgeS004G028082F02AtanRatio_exact : (q11EdgeS004G028082F02AtanReduced - (q11EdgeS004G028082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082F02AtanReduced * ((q11EdgeS004G028082F02AtanIndex : Rat) / 4)) = q11EdgeS004G028082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G028082F02AtanReduced = N3.frac (5501670349150000000000) (27244558166581763184221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G028082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G028082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108978232666327052736884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (1 : Int) * 27244558166581763184221) * (108978232666327052736884 : Int) = (-5237876769981763184221 : Int) * 27244558166581763184221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082F02AtanReduced - ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5237876769981763184221) (108978232666327052736884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (27244558166581763184221 : Int) = (1375417587287500000000 : Int) * 27244558166581763184221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082F02AtanReduced * ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (27244558166581763184221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27244558166581763184221 + (1375417587287500000000 : Int) * 1) * (27244558166581763184221 : Int) = (28619975753869263184221 : Int) * 1 * 27244558166581763184221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082F02AtanReduced * ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28619975753869263184221) (27244558166581763184221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108978232666327052736884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27244558166581763184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114479903015477052736884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28619975753869263184221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5237876769981763184221 : Int) * 27244558166581763184221 * (114479903015477052736884 : Int) = (-5237876769981763184221 : Int) * 108978232666327052736884 * (28619975753869263184221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F02AtanReduced - ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F02AtanReduced * ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5237876769981763184221) (114479903015477052736884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082F02AtanRatio = N3.frac (-5237876769981763184221) (114479903015477052736884) := rfl
  have hInt35 : (114479903015477052736884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (114479903015477052736884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5237876769981763184221 : Int) * 114479903015477052736884 = (-5237876769981763184221 : Int) * 114479903015477052736884 := rfl
  have hBridge38 : ((q11EdgeS004G028082F02AtanReduced - ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F02AtanReduced * ((q11EdgeS004G028082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082F02AtanDown_exact : rdn q11EdgeS004G028082F02AtanRatio = q11EdgeS004G028082F02AtanDown := by
  have hBridge1 : q11EdgeS004G028082F02AtanRatio = N3.frac (-5237876769981763184221) (114479903015477052736884) := rfl
  have hInt2 : 0 < (114479903015477052736884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-50306702415 : Int) * 114479903015477052736884 ≤ (-5237876769981763184221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44919658778304013852364 rfl
  have hInt4 : (-5237876769981763184221 : Int) * 1099511627776 < ((-50306702415 : Int)+1) * 114479903015477052736884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69560244237173038884519 rfl
  have hBridge5 : (rdn q11EdgeS004G028082F02AtanRatio) = N3.frac (-50306702415) 1099511627776 := root129_rdn_cert (-50306702415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-50306702415 : Int) * 1099511627776 = (-50306702415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082F02AtanRatio) = q11EdgeS004G028082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082F02AtanUp_exact : rup q11EdgeS004G028082F02AtanRatio = q11EdgeS004G028082F02AtanUp := by
  have hBridge1 : q11EdgeS004G028082F02AtanRatio = N3.frac (-5237876769981763184221) (114479903015477052736884) := rfl
  have hInt2 : 0 < (114479903015477052736884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-50306702414 : Int)-1) * 114479903015477052736884 < (-5237876769981763184221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44919658778304013852363 rfl
  have hInt4 : (-5237876769981763184221 : Int) * 1099511627776 ≤ (-50306702414 : Int) * 114479903015477052736884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69560244237173038884520 rfl
  have hBridge5 : (rup q11EdgeS004G028082F02AtanRatio) = N3.frac (-50306702414) 1099511627776 := root129_rup_cert (-50306702414 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F02AtanUp = N3.frac (-25153351207) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-50306702414 : Int) * 549755813888 = (-25153351207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082F02AtanRatio) = q11EdgeS004G028082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082F02AtanH0 : Rat := ((198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G028082F02AtanH1 : Rat := ((164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G028082F02AtanH2 : Rat := ((135844125254342506752606741073523059122301275911470473154663948363340362877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G028082F02AtanH3 : Rat := ((16050387067764011311469260335984058152581872042311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G028082F02AtanH4 : Rat := ((13275407136990078620277911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F02AtanP1 : Rat := ((2530764307871366832225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082F02AtanP2 : Rat := ((6404767981995638404356654942451831298450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082F02AtanP3 : Rat := ((16208958209031882691031900896443045773205948065022904656821390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082F02AtanP4 : Rat := ((41021052903196482307746164791591639401750544888584824990894536220737077761525562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082F02AtanP5 : Rat := ((103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082F02AtanP6 : Rat := ((262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082F02AtanH6_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 6 0 = q11EdgeS004G028082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082F02AtanH5_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 5 1 = q11EdgeS004G028082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2530764307871366832225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH6)) = q11EdgeS004G028082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F02AtanDown ^ 2) 5 0 q11EdgeS004G028082F02AtanH6 q11EdgeS004G028082F02AtanH5 q11EdgeS004G028082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fab012bc1d933c5b : q11EdgeS004G028082F02AtanH4 = N3.frac (13275407136990078620277911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanH4_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 4 2 = q11EdgeS004G028082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH4 = N3.frac (13275407136990078620277911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fab012bc1d933c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2530764307871366832225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2530764307871366832225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH5) = N3.frac (-2530764307871366832225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2530764307871366832225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275407136990078620277911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH5)) = N3.frac (13275407136990078620277911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275407136990078620277911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275407136990078620277911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH5)) = q11EdgeS004G028082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F02AtanDown ^ 2) 4 1 q11EdgeS004G028082F02AtanH5 q11EdgeS004G028082F02AtanH4 q11EdgeS004G028082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c176c11fbc8765c : q11EdgeS004G028082F02AtanH3 = N3.frac (16050387067764011311469260335984058152581872042311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanH3_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 3 3 = q11EdgeS004G028082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH3 = N3.frac (16050387067764011311469260335984058152581872042311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c176c11fbc8765c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F02AtanH4 = N3.frac (13275407136990078620277911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fab012bc1d933c5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2530764307871366832225 : Int) * (13275407136990078620277911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3732991839417255538753260556436437661912275775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH4) = N3.frac (-3732991839417255538753260556436437661912275775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3732991839417255538753260556436437661912275775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16050387067764011311469260335984058152581872042311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH4)) = N3.frac (16050387067764011311469260335984058152581872042311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16050387067764011311469260335984058152581872042311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16050387067764011311469260335984058152581872042311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH4)) = q11EdgeS004G028082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F02AtanDown ^ 2) 3 2 q11EdgeS004G028082F02AtanH4 q11EdgeS004G028082F02AtanH3 q11EdgeS004G028082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cfb1524c0416ba3c : q11EdgeS004G028082F02AtanH2 = N3.frac (135844125254342506752606741073523059122301275911470473154663948363340362877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanH2_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 2 4 = q11EdgeS004G028082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH2 = N3.frac (135844125254342506752606741073523059122301275911470473154663948363340362877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfb1524c0416ba3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F02AtanH3 = N3.frac (16050387067764011311469260335984058152581872042311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c176c11fbc8765c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2530764307871366832225 : Int) * (16050387067764011311469260335984058152581872042311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-40619746718617325061433296736333319282996829590437324139945827238271975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH3) = N3.frac (-40619746718617325061433296736333319282996829590437324139945827238271975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-40619746718617325061433296736333319282996829590437324139945827238271975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135844125254342506752606741073523059122301275911470473154663948363340362877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH3)) = N3.frac (135844125254342506752606741073523059122301275911470473154663948363340362877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135844125254342506752606741073523059122301275911470473154663948363340362877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135844125254342506752606741073523059122301275911470473154663948363340362877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH3)) = q11EdgeS004G028082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F02AtanDown ^ 2) 2 3 q11EdgeS004G028082F02AtanH3 q11EdgeS004G028082F02AtanH2 q11EdgeS004G028082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_103b2306e5e30b78 : q11EdgeS004G028082F02AtanH1 = N3.frac (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanH1_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 1 5 = q11EdgeS004G028082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH1 = N3.frac (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_103b2306e5e30b78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F02AtanH2 = N3.frac (135844125254342506752606741073523059122301275911470473154663948363340362877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfb1524c0416ba3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2530764307871366832225 : Int) * (135844125254342506752606741073523059122301275911470473154663948363340362877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-68757892725539475588331234410129525699717480125039883397455787366406856966262859311722695462265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH2) = N3.frac (-68757892725539475588331234410129525699717480125039883397455787366406856966262859311722695462265) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-68757892725539475588331234410129525699717480125039883397455787366406856966262859311722695462265 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH2)) = N3.frac (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH2)) = q11EdgeS004G028082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F02AtanDown ^ 2) 1 4 q11EdgeS004G028082F02AtanH2 q11EdgeS004G028082F02AtanH1 q11EdgeS004G028082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1147ecc2a705e15b : q11EdgeS004G028082F02AtanH0 = N3.frac (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanH0_exact : hsum (-q11EdgeS004G028082F02AtanDown ^ 2) 0 6 = q11EdgeS004G028082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge8 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (-2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F02AtanH0 = N3.frac (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1147ecc2a705e15b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F02AtanH1 = N3.frac (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_103b2306e5e30b78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2530764307871366832225 : Int) * (164264728087733457917651677671825124247309095781087143635729836440211698314210533773832912607729557 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-138571770295543678529262898738791123758261707349588131013694098791458394174093575975558450441907804939988189044197524775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH1) = N3.frac (-138571770295543678529262898738791123758261707349588131013694098791458394174093575975558450441907804939988189044197524775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-138571770295543678529262898738791123758261707349588131013694098791458394174093575975558450441907804939988189044197524775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH1)) = N3.frac (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F02AtanDown ^ 2)) * q11EdgeS004G028082F02AtanH1)) = q11EdgeS004G028082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F02AtanDown ^ 2) 0 5 q11EdgeS004G028082F02AtanH1 q11EdgeS004G028082F02AtanH0 q11EdgeS004G028082F02AtanH1_exact hBridge33
theorem q11EdgeS004G028082F02AtanP0_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fcca88922e54f7da : q11EdgeS004G028082F02AtanP1 = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanP1_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP1 = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcca88922e54f7da
  have hBridge2 : q11EdgeS004G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge10 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2530764307871366832225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02AtanP0 * (q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2530764307871366832225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2530764307871366832225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F02AtanP0 * (q11EdgeS004G028082F02AtanDown ^ 2)) = q11EdgeS004G028082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02AtanDown ^ 2) 0 q11EdgeS004G028082F02AtanP0 q11EdgeS004G028082F02AtanP1 q11EdgeS004G028082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1b820600b4fca11 : q11EdgeS004G028082F02AtanP2 = N3.frac (6404767981995638404356654942451831298450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanP2_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP2 = N3.frac (6404767981995638404356654942451831298450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1b820600b4fca11
  have hBridge2 : q11EdgeS004G028082F02AtanP1 = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcca88922e54f7da
  have hBridge3 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge10 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2530764307871366832225 : Int) * (2530764307871366832225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6404767981995638404356654942451831298450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02AtanP1 * (q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (6404767981995638404356654942451831298450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6404767981995638404356654942451831298450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6404767981995638404356654942451831298450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F02AtanP1 * (q11EdgeS004G028082F02AtanDown ^ 2)) = q11EdgeS004G028082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02AtanDown ^ 2) 1 q11EdgeS004G028082F02AtanP1 q11EdgeS004G028082F02AtanP2 q11EdgeS004G028082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_991aa1c8a31f78ea : q11EdgeS004G028082F02AtanP3 = N3.frac (16208958209031882691031900896443045773205948065022904656821390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanP3_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP3 = N3.frac (16208958209031882691031900896443045773205948065022904656821390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_991aa1c8a31f78ea
  have hBridge2 : q11EdgeS004G028082F02AtanP2 = N3.frac (6404767981995638404356654942451831298450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1b820600b4fca11
  have hBridge3 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge10 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6404767981995638404356654942451831298450625 : Int) * (2530764307871366832225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16208958209031882691031900896443045773205948065022904656821390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02AtanP2 * (q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (16208958209031882691031900896443045773205948065022904656821390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16208958209031882691031900896443045773205948065022904656821390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16208958209031882691031900896443045773205948065022904656821390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F02AtanP2 * (q11EdgeS004G028082F02AtanDown ^ 2)) = q11EdgeS004G028082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02AtanDown ^ 2) 2 q11EdgeS004G028082F02AtanP2 q11EdgeS004G028082F02AtanP3 q11EdgeS004G028082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1f07279c47e3f19a : q11EdgeS004G028082F02AtanP4 = N3.frac (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanP4_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP4 = N3.frac (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f07279c47e3f19a
  have hBridge2 : q11EdgeS004G028082F02AtanP3 = N3.frac (16208958209031882691031900896443045773205948065022904656821390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_991aa1c8a31f78ea
  have hBridge3 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge10 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16208958209031882691031900896443045773205948065022904656821390625 : Int) * (2530764307871366832225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02AtanP3 * (q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F02AtanP3 * (q11EdgeS004G028082F02AtanDown ^ 2)) = q11EdgeS004G028082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02AtanDown ^ 2) 3 q11EdgeS004G028082F02AtanP3 q11EdgeS004G028082F02AtanP4 q11EdgeS004G028082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8784f9fc22c9e270 : q11EdgeS004G028082F02AtanP5 = N3.frac (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanP5_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP5 = N3.frac (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8784f9fc22c9e270
  have hBridge2 : q11EdgeS004G028082F02AtanP4 = N3.frac (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f07279c47e3f19a
  have hBridge3 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge10 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41021052903196482307746164791591639401750544888584824990894536220737077761525562890625 : Int) * (2530764307871366832225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02AtanP4 * (q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F02AtanP4 * (q11EdgeS004G028082F02AtanDown ^ 2)) = q11EdgeS004G028082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02AtanDown ^ 2) 4 q11EdgeS004G028082F02AtanP4 q11EdgeS004G028082F02AtanP5 q11EdgeS004G028082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a8f285c3fd644f8e : q11EdgeS004G028082F02AtanP6 = N3.frac (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanP6_exact : (q11EdgeS004G028082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G028082F02AtanP6 = N3.frac (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a8f285c3fd644f8e
  have hBridge2 : q11EdgeS004G028082F02AtanP5 = N3.frac (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8784f9fc22c9e270
  have hBridge3 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-50306702415 : Int) * (-50306702415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2530764307871366832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F02AtanDown ^ 2) = (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanDown) := pow_two q11EdgeS004G028082F02AtanDown
  have hBridge10 : (q11EdgeS004G028082F02AtanDown ^ 2) = N3.frac (2530764307871366832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103814616558712768555193441835964247911407146463129633248031316784281856126076543235341518641238920400390625 : Int) * (2530764307871366832225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F02AtanP5 * (q11EdgeS004G028082F02AtanDown ^ 2)) = N3.frac (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F02AtanP5 * (q11EdgeS004G028082F02AtanDown ^ 2)) = q11EdgeS004G028082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F02AtanDown ^ 2) 5 q11EdgeS004G028082F02AtanP5 q11EdgeS004G028082F02AtanP6 q11EdgeS004G028082F02AtanP5_exact hBridge19
def q11EdgeS004G028082F02AtanSeries : QI := ⟨((-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915 : Rat) / (1001 * 2 ^ 520)), ((-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G028082F02AtanShifted : QI := ⟨((326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961 : Rat) / (477313995361328125 * 2 ^ 520)), ((326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G028082F02AtanPositive : QI := ⟨((2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G028082F02AtanValue : QI := ⟨((754011789975 : Rat) / 549755813888), ((94251473747 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_c873a1ba98b2f121 : q11EdgeS004G028082F02AtanSeries.lo = N3.frac (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c372ffc0601f3f69 : q11EdgeS004G028082F02AtanSeries.hi = N3.frac (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanSeries_exact : atser q11EdgeS004G028082F02AtanRatio = q11EdgeS004G028082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082F02AtanRatio q11EdgeS004G028082F02AtanDown q11EdgeS004G028082F02AtanUp q11EdgeS004G028082F02AtanH0 q11EdgeS004G028082F02AtanP6 q11EdgeS004G028082F02AtanSeries
    q11EdgeS004G028082F02AtanDown_exact q11EdgeS004G028082F02AtanUp_exact q11EdgeS004G028082F02AtanH0_exact q11EdgeS004G028082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F02AtanDown = N3.frac (-50306702415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F02AtanUp = N3.frac (-25153351207) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082F02AtanH0 = N3.frac (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1147ecc2a705e15b
  have hBridge7 : q11EdgeS004G028082F02AtanP6 = N3.frac (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a8f285c3fd644f8e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-50306702415 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50306702414 rfl
  have hBridge11 : q11EdgeS004G028082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-50306702415 : Int) * (198694668842396417724976513345493123199629084340500622356947076354838408501122678410507133752128705215624556052857359465177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-9995673576901409121952424769735998630232672984296501341033232478087138761878184776205127586902941146061682949717582193057342894302455 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanH0) = N3.frac (-9995673576901409121952424769735998630232672984296501341033232478087138761878184776205127586902941146061682949717582193057342894302455) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G028082F02AtanDown) = N3.frac (50306702415) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-50306702415) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (50306702415 : Int) * (262730326222142058094054097938537367026987459194527184993922015818733626335498962214067144029280389772959886926089182558837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) = N3.frac (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) / (13 : Rat)) = N3.frac (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-9995673576901409121952424769735998630232672984296501341033232478087138761878184776205127586902941146061682949717582193057342894302455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanH0) - (((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) / (13 : Rat))) = N3.frac (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-9995673576901409121952424769735998630232672984296501341033232478087138761878184776205127586902941146061682949717582193057342894302455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (13217096336653171700393221585905264283384291383636034692116888433509955122213753242644405341509952614903502445322817606738065991898193359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-157092362330225764363061023571709477012711881565247997779566150577221231363220604518095009228534192362743833078889878826720677790946765027598845804977417335165 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanH0) + (((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) / (13 : Rat))) = N3.frac (-157092362330225764363061023571709477012711881565247997779566150577221231363220604518095009228534192362743833078889878826720677790946765027598845804977417335165) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25153351207 : Int) * 1099511627776 - (-50306702415 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G028082F02AtanUp - q11EdgeS004G028082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-157092362330225764363061023571709477012711881565247997779566150577221231363220604518095009228534192362743833078889878826720677790946765027598845804977417335165 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanH0) + (((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F02AtanUp - q11EdgeS004G028082F02AtanDown)) = N3.frac (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G028082F02AtanSeries.lo = N3.frac (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c873a1ba98b2f121
  have hBridge53 : q11EdgeS004G028082F02AtanSeries.hi = N3.frac (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c372ffc0601f3f69
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanH0) - (((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) / (13 : Rat))) = q11EdgeS004G028082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G028082F02AtanDown * q11EdgeS004G028082F02AtanH0) + (((-q11EdgeS004G028082F02AtanDown) * q11EdgeS004G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F02AtanUp - q11EdgeS004G028082F02AtanDown)) = q11EdgeS004G028082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_38e8644fbc45fa61 : q11EdgeS004G028082F02AtanShifted.lo = N3.frac (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cfc83eaae02d22f : q11EdgeS004G028082F02AtanShifted.hi = N3.frac (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanShifted_exact : atanS q11EdgeS004G028082F02AtanReduced = q11EdgeS004G028082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082F02AtanReduced q11EdgeS004G028082F02AtanRatio q11EdgeS004G028082F02AtanIndex q11EdgeS004G028082F02AtanSeries q11EdgeS004G028082F02AtanShifted
    q11EdgeS004G028082F02AtanIndex_exact q11EdgeS004G028082F02AtanRatio_exact q11EdgeS004G028082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082F02AtanSeries.lo = N3.frac (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c873a1ba98b2f121
  have hBridge9 : q11EdgeS004G028082F02AtanSeries.hi = N3.frac (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c372ffc0601f3f69
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-157092362330225766398493859416297918873268005794658697420747023657170573949221423278628098049452191729982255671422581521860054370660676465261008557299194678915 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G028082F02AtanSeries.lo) = N3.frac (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-157092362327100894064194715348096498185688922093193651038758514455211215246635607407536423842793765953577277615758892068668149761428421603943878231385820868989 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G028082F02AtanSeries.hi) = N3.frac (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082F02AtanShifted.lo = N3.frac (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38e8644fbc45fa61
  have hBridge21 : q11EdgeS004G028082F02AtanShifted.hi = N3.frac (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cfc83eaae02d22f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G028082F02AtanSeries.lo) = q11EdgeS004G028082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G028082F02AtanSeries.hi) = q11EdgeS004G028082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eb63f75962bd2ba7 : q11EdgeS004G028082F02AtanPositive.lo = N3.frac (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76cb409f1e8b5a06 : q11EdgeS004G028082F02AtanPositive.hi = N3.frac (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F02AtanPositive_exact : atanP q11EdgeS004G028082F02AtanMagnitude = q11EdgeS004G028082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082F02AtanMagnitude q11EdgeS004G028082F02AtanReduced q11EdgeS004G028082F02AtanShifted q11EdgeS004G028082F02AtanPositive
    q11EdgeS004G028082F02AtanReduced_exact q11EdgeS004G028082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F02AtanMagnitude = N3.frac (27244558166581763184221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (27244558166581763184221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21742887817431763184220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082F02AtanShifted.lo = N3.frac (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38e8644fbc45fa61
  have hBridge24 : q11EdgeS004G028082F02AtanShifted.hi = N3.frac (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cfc83eaae02d22f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (326448907307251776664946322767806072274668398746346326570204246576828819420490292249235739168064673176178522907603834939301268291101288640901130386273948717919584261666549087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F02AtanShifted.hi) = N3.frac (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (326448907305761721418034889297083797011704166110206685288849717225879146999325935162226117102883189199537983616238304227781941977636586416068457582442328420305302320100364961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F02AtanShifted.lo) = N3.frac (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082F02AtanPositive.lo = N3.frac (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb63f75962bd2ba7
  have hBridge46 : q11EdgeS004G028082F02AtanPositive.hi = N3.frac (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76cb409f1e8b5a06
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F02AtanShifted.hi) = q11EdgeS004G028082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F02AtanShifted.lo) = q11EdgeS004G028082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082F02AtanValue_exact : atanI q11EdgeS004G028082F02AtanArgument = q11EdgeS004G028082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082F02AtanArgument q11EdgeS004G028082F02AtanMagnitude q11EdgeS004G028082F02AtanPositive q11EdgeS004G028082F02AtanValue
    q11EdgeS004G028082F02AtanMagnitude_exact q11EdgeS004G028082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F02AtanArgument = N3.frac (27244558166581763184221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (27244558166581763184221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27244558166581763184221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F02AtanPositive.lo = N3.frac (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb63f75962bd2ba7
  have hBridge10 : q11EdgeS004G028082F02AtanPositive.hi = N3.frac (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76cb409f1e8b5a06
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1508023579950 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1588008463277106956563728825165858379403409518985958851141947986059083430759526022238581947185497465057417671925359715636437809349336973499821485629564292630328577462766665728 rfl
  have hInt13 : (2247036979188358993332050191439460422939713025023867735417327123053461975488921002485053810576367254766785568869935397772946422315535610848777066500238822853578740153016341153 : Int) * 1099511627776 < ((1508023579950 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50323535974912049377872618096354996281019825058595075994439343673031534341013592480494734023617565596601113480484099903675427551878665723369442428918395369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G028082F02AtanPositive.lo) = N3.frac (1508023579950) 1099511627776 := root129_rdn_cert (1508023579950 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1508023579952 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1588009543039673179196984653094484968734956366501383519659040851043078415998356465086084202366402804263188596974391512185117374029685086689440908797917358979257458715938258943 rfl
  have hInt17 : (2247036979189849048587153284906442793232385264876318443577103799124634417545767296220724007467051436817021491567346503637735842556029532151310305488576521347308976734874938719 : Int) * 1099511627776 ≤ (1508023579952 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50322456212345826744616790167728406949472977543170407477346478689036549102183149632992478842712226390830188431452303354995862871530552533750019260565329020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G028082F02AtanPositive.hi) = N3.frac (1508023579952) 1099511627776 := root129_rup_cert (1508023579952 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082F02AtanValue.lo = N3.frac (754011789975) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G028082F02AtanValue.hi = N3.frac (94251473747) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1508023579950 : Int) * 549755813888 = (754011789975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082F02AtanPositive.lo) = q11EdgeS004G028082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1508023579952 : Int) * 68719476736 = (94251473747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082F02AtanPositive.hi) = q11EdgeS004G028082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082F02 : EV := ⟨⟨((3819134264689 : Rat) / 1099511627776), ((3819134264707 : Rat) / 1099511627776)⟩, ⟨((1657705612619 : Rat) / 1099511627776), ((3315411225245 : Rat) / 2199023255552)⟩, ⟨((754011789975 : Rat) / 549755813888), ((94251473747 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G028082F02AtU_exact : edge q11EdgeS004G028082F02U q11EdgeS004G028082Y = q11EdgeS004G028082F02 := by
  refine q11Edge082_exact q11EdgeS004G028082F02U q11EdgeS004G028082Y q11EdgeS004G028082F02LogArgument q11EdgeS004G028082F02AtanArgument q11EdgeS004G028082F02LogValue q11EdgeS004G028082F02AtanValue q11EdgeS004G028082F02
    q11EdgeS004G028082F02LogArgument_exact q11EdgeS004G028082F02AtanArgument_exact q11EdgeS004G028082F02LogValue_exact q11EdgeS004G028082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F02U = N3.frac (27244558166581763184221) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (27244558166581763184221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27244558166581763184221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082F02LogValue.lo = N3.frac (1657705612619) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G028082F02LogValue.hi = N3.frac (3315411225245) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1657705612619 : Int) * (1099511627776 : Int) = (1657705612619 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) = N3.frac (1657705612619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3315411225245 : Int) * (2199023255552 : Int) = (3315411225245 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) = N3.frac (3315411225245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082F02AtanValue.lo = N3.frac (754011789975) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G028082F02AtanValue.hi = N3.frac (94251473747) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1657705612619 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (558193984843 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) - (1 : Rat)) = N3.frac (558193984843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27244558166581763184221 : Int) * (558193984843 : Int) * (6766810520008349904025440747520000 : Int) = (15207748488291172587973272290762303 : Int) * 6154378315848907645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) - (1 : Rat))) = N3.frac (15207748488291172587973272290762303) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (754011789975 : Int) * (5286570718756523362519875584 : Int) = (6481756730960897999642578125 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.lo) = N3.frac (6481756730960897999642578125) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15207748488291172587973272290762303 : Int) * 5286570718756523362519875584 + (6481756730960897999642578125 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (23504397103921122027515772290762303 : Int) * 6766810520008349904025440747520000 * 5286570718756523362519875584 := rfl
  have hBridge57 : ((q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.lo)) = N3.frac (23504397103921122027515772290762303) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3315411225245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1116387969693 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) - (1 : Rat)) = N3.frac (1116387969693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27244558166581763184221 : Int) * (1116387969693 : Int) * (13533621040016699808050881495040000 : Int) = (30415496976773057083112616923814153 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) - (1 : Rat))) = N3.frac (30415496976773057083112616923814153) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (660821339844565420314984448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (94251473747 : Int) * (660821339844565420314984448 : Int) = (810219591371186794945390625 : Int) * 1230875663169781529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.hi) = N3.frac (810219591371186794945390625) (660821339844565420314984448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (660821339844565420314984448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((30415496976773057083112616923814153 : Int) * 660821339844565420314984448 + (810219591371186794945390625 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (47008794208054962643594216923814153 : Int) * 13533621040016699808050881495040000 * 660821339844565420314984448 := rfl
  have hBridge77 : ((q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.hi)) = N3.frac (47008794208054962643594216923814153) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3819134264689 : Int) * 6766810520008349904025440747520000 ≤ (23504397103921122027515772290762303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3933979931770882500882439107248128 rfl
  have hInt80 : (23504397103921122027515772290762303 : Int) * 1099511627776 < ((3819134264689 : Int)+1) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2832830588237467403143001640271871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.lo))) = N3.frac (3819134264689) 1099511627776 := root129_rdn_cert (3819134264689 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3819134264707 : Int)-1) * 13533621040016699808050881495040000 < (47008794208054962643594216923814153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11682963752014951528214357478473727 rfl
  have hInt84 : (47008794208054962643594216923814153 : Int) * 1099511627776 ≤ (3819134264707 : Int) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1850657288001748279836524016566272 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.hi))) = N3.frac (3819134264707) 1099511627776 := root129_rup_cert (3819134264707 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082F02.g.lo = N3.frac (3819134264689) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3819134264689 : Int) * 1099511627776 = (3819134264689 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.lo))) = q11EdgeS004G028082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082F02.g.hi = N3.frac (3819134264707) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3819134264707 : Int) * 1099511627776 = (3819134264707 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F02AtanValue.hi))) = q11EdgeS004G028082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082F02.l.lo = N3.frac (1657705612619) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1657705612619 : Int) * 1099511627776 = (1657705612619 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.lo) = q11EdgeS004G028082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082F02.l.hi = N3.frac (3315411225245) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3315411225245 : Int) * 2199023255552 = (3315411225245 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F02LogValue.hi) = q11EdgeS004G028082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082F02.a.lo = N3.frac (754011789975) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (754011789975 : Int) * 549755813888 = (754011789975 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G028082F02AtanValue.lo = q11EdgeS004G028082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082F02.a.hi = N3.frac (94251473747) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (94251473747 : Int) * 68719476736 = (94251473747 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G028082F02AtanValue.hi = q11EdgeS004G028082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082F02_exact : edge (q11EdgeS004G028082X + frequencyEdge 2) q11EdgeS004G028082Y = q11EdgeS004G028082F02 := by
  rw [q11EdgeS004G028082F02U_exact]
  exact q11EdgeS004G028082F02AtU_exact

end Li2Lean.P0.Q11Data
end
