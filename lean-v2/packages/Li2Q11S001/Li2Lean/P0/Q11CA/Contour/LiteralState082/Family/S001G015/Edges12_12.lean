/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082F03U : Rat := ((29562386421431116672941 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082F03LogArgument : Rat := ((874172540104035580676643794654009717161589481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082F03AtanArgument : Rat := ((9854128807143705557647 : Rat) / 162565943550000000000)
theorem q11EdgeS001G015082F03U_exact : q11EdgeS001G015082X + frequencyEdge 3 = q11EdgeS001G015082F03U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 2 + (7 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (29562386421431116672941 : Int) * 5009071115120639045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G015082X + frequencyEdge 3) = N3.frac (29562386421431116672941) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082F03U = N3.frac (29562386421431116672941) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29562386421431116672941 : Int) * 5009071115120639045000 = (29562386421431116672941 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X + frequencyEdge 3) = q11EdgeS001G015082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082F03LogArgument_exact : q11EdgeS001G015082F03U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082F03LogArgument := by
  have hBridge1 : q11EdgeS001G015082F03U = N3.frac (29562386421431116672941) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29562386421431116672941 : Int) * (29562386421431116672941 : Int) * (25090793436335922336315924129178512025000000 : Int) = (873934690930014864597221294654009717161589481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082F03U * q11EdgeS001G015082F03U) = N3.frac (873934690930014864597221294654009717161589481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03U ^ 2) = (q11EdgeS001G015082F03U * q11EdgeS001G015082F03U) := pow_two q11EdgeS001G015082F03U
  have hBridge8 : (q11EdgeS001G015082F03U ^ 2) = N3.frac (873934690930014864597221294654009717161589481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((873934690930014864597221294654009717161589481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (874172540104035580676643794654009717161589481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082F03U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (874172540104035580676643794654009717161589481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082F03LogArgument = N3.frac (874172540104035580676643794654009717161589481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (874172540104035580676643794654009717161589481 : Int) * 25090793436335922336315924129178512025000000 = (874172540104035580676643794654009717161589481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082F03U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082F03AtanArgument_exact : q11EdgeS001G015082F03U / q11EdgeS001G015082Y = q11EdgeS001G015082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G015082F03U = N3.frac (29562386421431116672941) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29562386421431116672941 : Int) * 1001814223024127809 * (162565943550000000000 : Int) = (9854128807143705557647 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082F03U / q11EdgeS001G015082Y) = N3.frac (9854128807143705557647) (162565943550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082F03AtanArgument = N3.frac (9854128807143705557647) (162565943550000000000) := rfl
  have hInt10 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9854128807143705557647 : Int) * 162565943550000000000 = (9854128807143705557647 : Int) * 162565943550000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082F03U / q11EdgeS001G015082Y) = q11EdgeS001G015082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082F03LogK : Int := 5
def q11EdgeS001G015082F03LogDown : Rat := ((37409562997 : Rat) / 34359738368)
def q11EdgeS001G015082F03LogUp : Rat := ((1197106015905 : Rat) / 1099511627776)
def q11EdgeS001G015082F03LogY : Rat := ((3049824629 : Rat) / 71769301365)
theorem q11EdgeS001G015082F03LogK_exact : logRed q11EdgeS001G015082F03LogArgument = q11EdgeS001G015082F03LogK := by
  have hBridge1 : q11EdgeS001G015082F03LogArgument = N3.frac (874172540104035580676643794654009717161589481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-443886680515103972094560317663061723951079 : Int) * 874172540104035580676643794654009717161589481 + (15465176420538997657916959490065052354242525 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082F03LogArgument.num = (874172540104035580676643794654009717161589481 : Int) ∧ q11EdgeS001G015082F03LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (-443886680515103972094560317663061723951079) (15465176420538997657916959490065052354242525) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 874172540104035580676643794654009717161589481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (874172540104035580676643794654009717161589481 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 874172540104035580676643794654009717161589481 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802905389962749514762109572133712384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (874172540104035580676643794654009717161589481 : Int) * 1 * (802905389962749514762109572133712384800000000 : Int) = (874172540104035580676643794654009717161589481 : Int) * 25090793436335922336315924129178512025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082F03LogArgument / pow2z (5 : Int)) = N3.frac (874172540104035580676643794654009717161589481) (802905389962749514762109572133712384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (802905389962749514762109572133712384800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802905389962749514762109572133712384799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (874172540104035580676643794654009717161589481 : Int) * 3 ≤ (4 : Int) * 802905389962749514762109572133712384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589103939538891317018506904572820387715231557 rfl
  have hBridge42 : (q11EdgeS001G015082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (802905389962749514762109572133712384800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802905389962749514762109572133712384799999999 rfl
  have hInt45 : (2 : Int) * 802905389962749514762109572133712384800000000 ≤ (874172540104035580676643794654009717161589481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016706840386607712505712239694604381884768443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G015082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 874172540104035580676643794654009717161589481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G015082F03LogDown_exact : rdn (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK) = q11EdgeS001G015082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogArgument = N3.frac (874172540104035580676643794654009717161589481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802905389962749514762109572133712384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874172540104035580676643794654009717161589481 : Int) * 1 * (802905389962749514762109572133712384800000000 : Int) = (874172540104035580676643794654009717161589481 : Int) * 25090793436335922336315924129178512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK) = N3.frac (874172540104035580676643794654009717161589481) (802905389962749514762109572133712384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802905389962749514762109572133712384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197106015904 : Int) * 802905389962749514762109572133712384800000000 ≤ (874172540104035580676643794654009717161589481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714259110019765929269177508710044818589024256 rfl
  have hInt18 : (874172540104035580676643794654009717161589481 : Int) * 1099511627776 < ((1197106015904 : Int)+1) * 802905389962749514762109572133712384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88646279942983585492932063423667566210975743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK)) = N3.frac (1197106015904) 1099511627776 := root129_rdn_cert (1197106015904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F03LogDown = N3.frac (37409562997) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197106015904 : Int) * 34359738368 = (37409562997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK)) = q11EdgeS001G015082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F03LogUp_exact : rup (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK) = q11EdgeS001G015082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogArgument = N3.frac (874172540104035580676643794654009717161589481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802905389962749514762109572133712384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874172540104035580676643794654009717161589481 : Int) * 1 * (802905389962749514762109572133712384800000000 : Int) = (874172540104035580676643794654009717161589481 : Int) * 25090793436335922336315924129178512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK) = N3.frac (874172540104035580676643794654009717161589481) (802905389962749514762109572133712384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802905389962749514762109572133712384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197106015905 : Int)-1) * 802905389962749514762109572133712384800000000 < (874172540104035580676643794654009717161589481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714259110019765929269177508710044818589024255 rfl
  have hInt18 : (874172540104035580676643794654009717161589481 : Int) * 1099511627776 ≤ (1197106015905 : Int) * 802905389962749514762109572133712384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88646279942983585492932063423667566210975744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK)) = N3.frac (1197106015905) 1099511627776 := root129_rup_cert (1197106015905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082F03LogUp = N3.frac (1197106015905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197106015905 : Int) * 1099511627776 = (1197106015905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082F03LogArgument / pow2z q11EdgeS001G015082F03LogK)) = q11EdgeS001G015082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082F03LogY_exact : logCoordinate q11EdgeS001G015082F03LogDown = q11EdgeS001G015082F03LogY := by
  have hBridge1 : q11EdgeS001G015082F03LogDown = N3.frac (37409562997) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((37409562997 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (3049824629 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082F03LogDown - (1 : Rat)) = N3.frac (3049824629) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((37409562997 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (71769301365 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082F03LogDown + (1 : Rat)) = N3.frac (71769301365) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3049824629 : Int) * 34359738368 * (71769301365 : Int) = (3049824629 : Int) * 34359738368 * (71769301365 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082F03LogDown - (1 : Rat)) / (q11EdgeS001G015082F03LogDown + (1 : Rat))) = N3.frac (3049824629) (71769301365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082F03LogDown = ((q11EdgeS001G015082F03LogDown - (1 : Rat)) / (q11EdgeS001G015082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082F03LogDown = N3.frac (3049824629) (71769301365) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt23 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3049824629 : Int) * 71769301365 = (3049824629 : Int) * 71769301365 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082F03LogDown = q11EdgeS001G015082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082F03LogH0 : Rat := ((93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444 : Rat) / 93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375)
def q11EdgeS001G015082F03LogH1 : Rat := ((6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309 : Rat) / 18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375)
def q11EdgeS001G015082F03LogH2 : Rat := ((702412748338361384645560077610654272434797217341535715739117745824 : Rat) / 3507533133655610080657698997265958778660565491607839188404049234375)
def q11EdgeS001G015082F03LogH3 : Rat := ((97417448840135597289452813190000987876242989 : Rat) / 680964301016522587996890258496036113539949375)
def q11EdgeS001G015082F03LogH4 : Rat := ((2101587839815962754972 : Rat) / 18886386267540699831825)
def q11EdgeS001G015082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F03LogP1 : Rat := ((9301430267654987641 : Rat) / 5150832618420190863225)
def q11EdgeS001G015082F03LogP2 : Rat := ((86516605024048335026445669103862744881 : Rat) / 26531076662981399532346373707637770657400625)
def q11EdgeS001G015082F03LogP3 : Rat := ((804728168625434753317968159262685023270838356484391015721 : Rat) / 136657135077491301843806454438933458908853200971733994353404515625)
def q11EdgeS001G015082F03LogP4 : Rat := ((7485122944887185605359651433183367766687553590186646825896210552215691704161 : Rat) / 703898028896996234702428324192167417489805839686162847246061114342174975388081750390625)
def q11EdgeS001G015082F03LogP5 : Rat := ((69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201 : Rat) / 3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625)
def q11EdgeS001G015082F03LogP6 : Rat := ((647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841 : Rat) / 18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625)
theorem q11EdgeS001G015082F03LogH6_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 6 0 = q11EdgeS001G015082F03LogH6 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082F03LogH5_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 5 1 = q11EdgeS001G015082F03LogH5 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9301430267654987641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5150832618420190863225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH6)) = q11EdgeS001G015082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 5 0 q11EdgeS001G015082F03LogH6 q11EdgeS001G015082F03LogH5 q11EdgeS001G015082F03LogH6_exact hBridge32
theorem q11EdgeS001G015082F03LogH4_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 4 2 = q11EdgeS001G015082F03LogH4 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH4 = N3.frac (2101587839815962754972) (18886386267540699831825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56659158802622099495475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9301430267654987641 : Int) * (1 : Int) * (56659158802622099495475 : Int) = (9301430267654987641 : Int) * 5150832618420190863225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH5) = N3.frac (9301430267654987641) (56659158802622099495475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56659158802622099495475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18886386267540699831825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56659158802622099495475 + (9301430267654987641 : Int) * 9) * (18886386267540699831825 : Int) = (2101587839815962754972 : Int) * 9 * 56659158802622099495475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH5)) = N3.frac (2101587839815962754972) (18886386267540699831825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18886386267540699831825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18886386267540699831825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2101587839815962754972 : Int) * 18886386267540699831825 = (2101587839815962754972 : Int) * 18886386267540699831825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH5)) = q11EdgeS001G015082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 4 1 q11EdgeS001G015082F03LogH5 q11EdgeS001G015082F03LogH4 q11EdgeS001G015082F03LogH5_exact hBridge32
theorem q11EdgeS001G015082F03LogH3_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 3 3 = q11EdgeS001G015082F03LogH3 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH3 = N3.frac (97417448840135597289452813190000987876242989) (680964301016522587996890258496036113539949375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F03LogH4 = N3.frac (2101587839815962754972) (18886386267540699831825) := rfl
  have hInt19 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18886386267540699831825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97280614430931798285270036928005159077135625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9301430267654987641 : Int) * (2101587839815962754972 : Int) * (97280614430931798285270036928005159077135625 : Int) = (19547772743399857740396608856546971301052 : Int) * 5150832618420190863225 * 18886386267540699831825 := rfl
  have hBridge23 : ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH4) = N3.frac (19547772743399857740396608856546971301052) (97280614430931798285270036928005159077135625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97280614430931798285270036928005159077135625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (680964301016522587996890258496036113539949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97280614430931798285270036928005159077135625 + (19547772743399857740396608856546971301052 : Int) * 7) * (680964301016522587996890258496036113539949375 : Int) = (97417448840135597289452813190000987876242989 : Int) * 7 * 97280614430931798285270036928005159077135625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH4)) = N3.frac (97417448840135597289452813190000987876242989) (680964301016522587996890258496036113539949375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (680964301016522587996890258496036113539949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (680964301016522587996890258496036113539949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97417448840135597289452813190000987876242989 : Int) * 680964301016522587996890258496036113539949375 = (97417448840135597289452813190000987876242989 : Int) * 680964301016522587996890258496036113539949375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH4)) = q11EdgeS001G015082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 3 2 q11EdgeS001G015082F03LogH4 q11EdgeS001G015082F03LogH3 q11EdgeS001G015082F03LogH4_exact hBridge32
theorem q11EdgeS001G015082F03LogH2_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 2 4 = q11EdgeS001G015082F03LogH2 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH2 = N3.frac (702412748338361384645560077610654272434797217341535715739117745824) (3507533133655610080657698997265958778660565491607839188404049234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F03LogH3 = N3.frac (97417448840135597289452813190000987876242989) (680964301016522587996890258496036113539949375) := rfl
  have hInt19 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (680964301016522587996890258496036113539949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3507533133655610080657698997265958778660565491607839188404049234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9301430267654987641 : Int) * (97417448840135597289452813190000987876242989 : Int) * (3507533133655610080657698997265958778660565491607839188404049234375 : Int) = (906121607239368514020278157462516702684119019967878058307898949 : Int) * 5150832618420190863225 * 680964301016522587996890258496036113539949375 := rfl
  have hBridge23 : ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH3) = N3.frac (906121607239368514020278157462516702684119019967878058307898949) (3507533133655610080657698997265958778660565491607839188404049234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3507533133655610080657698997265958778660565491607839188404049234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3507533133655610080657698997265958778660565491607839188404049234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3507533133655610080657698997265958778660565491607839188404049234375 + (906121607239368514020278157462516702684119019967878058307898949 : Int) * 5) * (3507533133655610080657698997265958778660565491607839188404049234375 : Int) = (702412748338361384645560077610654272434797217341535715739117745824 : Int) * 5 * 3507533133655610080657698997265958778660565491607839188404049234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH3)) = N3.frac (702412748338361384645560077610654272434797217341535715739117745824) (3507533133655610080657698997265958778660565491607839188404049234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3507533133655610080657698997265958778660565491607839188404049234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3507533133655610080657698997265958778660565491607839188404049234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702412748338361384645560077610654272434797217341535715739117745824 : Int) * 3507533133655610080657698997265958778660565491607839188404049234375 = (702412748338361384645560077610654272434797217341535715739117745824 : Int) * 3507533133655610080657698997265958778660565491607839188404049234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH3)) = q11EdgeS001G015082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 2 3 q11EdgeS001G015082F03LogH3 q11EdgeS001G015082F03LogH2 q11EdgeS001G015082F03LogH3_exact hBridge32
theorem q11EdgeS001G015082F03LogH1_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 1 5 = q11EdgeS001G015082F03LogH1 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH1 = N3.frac (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309) (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F03LogH2 = N3.frac (702412748338361384645560077610654272434797217341535715739117745824) (3507533133655610080657698997265958778660565491607839188404049234375) := rfl
  have hInt19 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3507533133655610080657698997265958778660565491607839188404049234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9301430267654987641 : Int) * (702412748338361384645560077610654272434797217341535715739117745824 : Int) * (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) = (6533443197781160209368711566189097707655865979756576738337234846653377758766499361184 : Int) * 5150832618420190863225 * 3507533133655610080657698997265958778660565491607839188404049234375 := rfl
  have hBridge23 : ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH2) = N3.frac (6533443197781160209368711566189097707655865979756576738337234846653377758766499361184) (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 + (6533443197781160209368711566189097707655865979756576738337234846653377758766499361184 : Int) * 3) * (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) = (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309 : Int) * 3 * 18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH2)) = N3.frac (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309) (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309 : Int) * 18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 = (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309 : Int) * 18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH2)) = q11EdgeS001G015082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 1 4 q11EdgeS001G015082F03LogH2 q11EdgeS001G015082F03LogH1 q11EdgeS001G015082F03LogH2_exact hBridge32
theorem q11EdgeS001G015082F03LogH0_exact : hsum (q11EdgeS001G015082F03LogY ^ 2) 0 6 = q11EdgeS001G015082F03LogH0 := by
  have hBridge1 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt2 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge6 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge8 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082F03LogH0 = N3.frac (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444) (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082F03LogH1 = N3.frac (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309) (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375) := rfl
  have hInt19 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9301430267654987641 : Int) * (6028772134872082279330144374099177002898216938850260936510193435329705944967910363814309 : Int) * (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) = (56076203612094163525022152375622210158328463200523658531587452236439696371394647955843602730184689013955069 : Int) * 5150832618420190863225 * 18066716075022903357362326987598963715571683218611513079315568601449157701627431593359375 := rfl
  have hBridge23 : ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH1) = N3.frac (56076203612094163525022152375622210158328463200523658531587452236439696371394647955843602730184689013955069) (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 + (56076203612094163525022152375622210158328463200523658531587452236439696371394647955843602730184689013955069 : Int) * 1) * (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) = (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444 : Int) * 1 * 93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH1)) = N3.frac (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444) (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444 : Int) * 93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 = (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444 : Int) * 93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082F03LogY ^ 2) * q11EdgeS001G015082F03LogH1)) = q11EdgeS001G015082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 0 5 q11EdgeS001G015082F03LogH1 q11EdgeS001G015082F03LogH0 q11EdgeS001G015082F03LogH1_exact hBridge32
theorem q11EdgeS001G015082F03LogP0_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F03LogP0 := by
  have hBridge1 : q11EdgeS001G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082F03LogP1_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F03LogP1 := by
  have hBridge1 : q11EdgeS001G015082F03LogP1 = N3.frac (9301430267654987641) (5150832618420190863225) := rfl
  have hBridge2 : q11EdgeS001G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt4 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge8 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge10 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9301430267654987641 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 1 * 5150832618420190863225 := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogP0 * (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9301430267654987641 : Int) * 5150832618420190863225 = (9301430267654987641 : Int) * 5150832618420190863225 := rfl
  have hBridge19 : (q11EdgeS001G015082F03LogP0 * (q11EdgeS001G015082F03LogY ^ 2)) = q11EdgeS001G015082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 0 q11EdgeS001G015082F03LogP0 q11EdgeS001G015082F03LogP1 q11EdgeS001G015082F03LogP0_exact hBridge19
theorem q11EdgeS001G015082F03LogP2_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F03LogP2 := by
  have hBridge1 : q11EdgeS001G015082F03LogP2 = N3.frac (86516605024048335026445669103862744881) (26531076662981399532346373707637770657400625) := rfl
  have hBridge2 : q11EdgeS001G015082F03LogP1 = N3.frac (9301430267654987641) (5150832618420190863225) := rfl
  have hBridge3 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt4 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge8 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge10 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge9.trans hBridge8
  have hInt11 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26531076662981399532346373707637770657400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9301430267654987641 : Int) * (9301430267654987641 : Int) * (26531076662981399532346373707637770657400625 : Int) = (86516605024048335026445669103862744881 : Int) * 5150832618420190863225 * 5150832618420190863225 := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogP1 * (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (86516605024048335026445669103862744881) (26531076662981399532346373707637770657400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26531076662981399532346373707637770657400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26531076662981399532346373707637770657400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86516605024048335026445669103862744881 : Int) * 26531076662981399532346373707637770657400625 = (86516605024048335026445669103862744881 : Int) * 26531076662981399532346373707637770657400625 := rfl
  have hBridge19 : (q11EdgeS001G015082F03LogP1 * (q11EdgeS001G015082F03LogY ^ 2)) = q11EdgeS001G015082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 1 q11EdgeS001G015082F03LogP1 q11EdgeS001G015082F03LogP2 q11EdgeS001G015082F03LogP1_exact hBridge19
theorem q11EdgeS001G015082F03LogP3_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F03LogP3 := by
  have hBridge1 : q11EdgeS001G015082F03LogP3 = N3.frac (804728168625434753317968159262685023270838356484391015721) (136657135077491301843806454438933458908853200971733994353404515625) := rfl
  have hBridge2 : q11EdgeS001G015082F03LogP2 = N3.frac (86516605024048335026445669103862744881) (26531076662981399532346373707637770657400625) := rfl
  have hBridge3 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt4 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge8 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge10 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge9.trans hBridge8
  have hInt11 : (26531076662981399532346373707637770657400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136657135077491301843806454438933458908853200971733994353404515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86516605024048335026445669103862744881 : Int) * (9301430267654987641 : Int) * (136657135077491301843806454438933458908853200971733994353404515625 : Int) = (804728168625434753317968159262685023270838356484391015721 : Int) * 26531076662981399532346373707637770657400625 * 5150832618420190863225 := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogP2 * (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (804728168625434753317968159262685023270838356484391015721) (136657135077491301843806454438933458908853200971733994353404515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136657135077491301843806454438933458908853200971733994353404515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136657135077491301843806454438933458908853200971733994353404515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (804728168625434753317968159262685023270838356484391015721 : Int) * 136657135077491301843806454438933458908853200971733994353404515625 = (804728168625434753317968159262685023270838356484391015721 : Int) * 136657135077491301843806454438933458908853200971733994353404515625 := rfl
  have hBridge19 : (q11EdgeS001G015082F03LogP2 * (q11EdgeS001G015082F03LogY ^ 2)) = q11EdgeS001G015082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 2 q11EdgeS001G015082F03LogP2 q11EdgeS001G015082F03LogP3 q11EdgeS001G015082F03LogP2_exact hBridge19
theorem q11EdgeS001G015082F03LogP4_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F03LogP4 := by
  have hBridge1 : q11EdgeS001G015082F03LogP4 = N3.frac (7485122944887185605359651433183367766687553590186646825896210552215691704161) (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625) := rfl
  have hBridge2 : q11EdgeS001G015082F03LogP3 = N3.frac (804728168625434753317968159262685023270838356484391015721) (136657135077491301843806454438933458908853200971733994353404515625) := rfl
  have hBridge3 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt4 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge8 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge10 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge9.trans hBridge8
  have hInt11 : (136657135077491301843806454438933458908853200971733994353404515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (804728168625434753317968159262685023270838356484391015721 : Int) * (9301430267654987641 : Int) * (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 : Int) = (7485122944887185605359651433183367766687553590186646825896210552215691704161 : Int) * 136657135077491301843806454438933458908853200971733994353404515625 * 5150832618420190863225 := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogP3 * (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (7485122944887185605359651433183367766687553590186646825896210552215691704161) (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7485122944887185605359651433183367766687553590186646825896210552215691704161 : Int) * 703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 = (7485122944887185605359651433183367766687553590186646825896210552215691704161 : Int) * 703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 := rfl
  have hBridge19 : (q11EdgeS001G015082F03LogP3 * (q11EdgeS001G015082F03LogY ^ 2)) = q11EdgeS001G015082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 3 q11EdgeS001G015082F03LogP3 q11EdgeS001G015082F03LogP4 q11EdgeS001G015082F03LogP3_exact hBridge19
theorem q11EdgeS001G015082F03LogP5_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F03LogP5 := by
  have hBridge1 : q11EdgeS001G015082F03LogP5 = N3.frac (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201) (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625) := rfl
  have hBridge2 : q11EdgeS001G015082F03LogP4 = N3.frac (7485122944887185605359651433183367766687553590186646825896210552215691704161) (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625) := rfl
  have hBridge3 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt4 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge8 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge10 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge9.trans hBridge8
  have hInt11 : (703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7485122944887185605359651433183367766687553590186646825896210552215691704161 : Int) * (9301430267654987641 : Int) * (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 : Int) = (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201 : Int) * 703898028896996234702428324192167417489805839686162847246061114342174975388081750390625 * 5150832618420190863225 := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogP4 * (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201) (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201 : Int) * 3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 = (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201 : Int) * 3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 := rfl
  have hBridge19 : (q11EdgeS001G015082F03LogP4 * (q11EdgeS001G015082F03LogY ^ 2)) = q11EdgeS001G015082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 4 q11EdgeS001G015082F03LogP4 q11EdgeS001G015082F03LogP5 q11EdgeS001G015082F03LogP4_exact hBridge19
theorem q11EdgeS001G015082F03LogP6_exact : (q11EdgeS001G015082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F03LogP6 := by
  have hBridge1 : q11EdgeS001G015082F03LogP6 = N3.frac (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841) (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625) := rfl
  have hBridge2 : q11EdgeS001G015082F03LogP5 = N3.frac (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201) (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625) := rfl
  have hBridge3 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hInt4 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge8 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge10 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge9.trans hBridge8
  have hInt11 : (3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69622349116692504110405609971965380154862848469884710075727924785177715389858998473478683274201 : Int) * (9301430267654987641 : Int) * (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 : Int) = (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841 : Int) * 3625660927284326288313056178525282492669312579481126955270137789647348709908822619294876691479755699697265625 * 5150832618420190863225 := rfl
  have hBridge15 : (q11EdgeS001G015082F03LogP5 * (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841) (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841 : Int) * 18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 = (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841 : Int) * 18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 := rfl
  have hBridge19 : (q11EdgeS001G015082F03LogP5 * (q11EdgeS001G015082F03LogY ^ 2)) = q11EdgeS001G015082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03LogY ^ 2) 5 q11EdgeS001G015082F03LogP5 q11EdgeS001G015082F03LogP6 q11EdgeS001G015082F03LogP5_exact hBridge19
def q11EdgeS001G015082F03LogPositive : QI := ⟨((3904120364933 : Rat) / 1099511627776), ((3904120364935 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082F03LogPositive_exact : logPos q11EdgeS001G015082F03LogArgument q11EdgeS001G015082F03LogK = q11EdgeS001G015082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082F03LogArgument q11EdgeS001G015082F03LogK q11EdgeS001G015082F03LogDown q11EdgeS001G015082F03LogUp q11EdgeS001G015082F03LogY q11EdgeS001G015082F03LogH0 q11EdgeS001G015082F03LogP6 q11EdgeS001G015082F03LogPositive
    q11EdgeS001G015082F03LogDown_exact q11EdgeS001G015082F03LogUp_exact q11EdgeS001G015082F03LogY_exact q11EdgeS001G015082F03LogH0_exact q11EdgeS001G015082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03LogDown = N3.frac (37409562997) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G015082F03LogUp = N3.frac (1197106015905) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082F03LogY = N3.frac (3049824629) (71769301365) := rfl
  have hBridge7 : q11EdgeS001G015082F03LogH0 = N3.frac (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444) (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375) := rfl
  have hBridge8 : q11EdgeS001G015082F03LogP6 = N3.frac (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841) (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (37409562997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37409562996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (71769301365 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71769301364 rfl
  have hInt15 : (0 : Int) * 71769301365 ≤ (3049824629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049824629 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G015082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3049824629 : Int) * (93114706670576468896893464067857872855337351336549448843798457386518389917364508543191012017377247647910439444 : Int) * (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) = (283983525726034704469598148303279467905758408209834576960192109249610758131403552925504858702032105860829578602524266276 : Int) * 71769301365 * 93058630466964374733368441915482250645179022873348925185266869934281950220993113895235168414647062958896484375 := rfl
  have hBridge21 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0) = N3.frac (283983525726034704469598148303279467905758408209834576960192109249610758131403552925504858702032105860829578602524266276) (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (283983525726034704469598148303279467905758408209834576960192109249610758131403552925504858702032105860829578602524266276 : Int) * (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) = (567967051452069408939196296606558935811516816419669153920384218499221516262807105851009717404064211721659157205048532552 : Int) * 1 * 6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) = N3.frac (567967051452069408939196296606558935811516816419669153920384218499221516262807105851009717404064211721659157205048532552) (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1340304088046582730793717342413113345399733837945188873287433712424439500104188058006964638914388151845293953063920667849282863666544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3049824629 : Int) * (647587425379246150873369507229493182477306126472922112096725827448421439714015176832494562118726245463222069149841 : Int) * (1340304088046582730793717342413113345399733837945188873287433712424439500104188058006964638914388151845293953063920667849282863666544189453125 : Int) = (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * 71769301365 * 18675172567587703600794516977713279505597899280110804423843978886200761613115196276189425310206768122484899056728064164140869140625 := rfl
  have hBridge31 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) = N3.frac (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989) (1340304088046582730793717342413113345399733837945188873287433712424439500104188058006964638914388151845293953063920667849282863666544189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (71769301365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3049824629 : Int) * (3049824629 : Int) * (5150832618420190863225 : Int) = (9301430267654987641 : Int) * 71769301365 * 71769301365 := rfl
  have hBridge36 : (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) = N3.frac (9301430267654987641) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G015082F03LogY ^ 2) = (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogY) := pow_two q11EdgeS001G015082F03LogY
  have hBridge38 : (q11EdgeS001G015082F03LogY ^ 2) = N3.frac (9301430267654987641) (5150832618420190863225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5150832618420190863225 - (9301430267654987641 : Int) * 1) * (5150832618420190863225 : Int) = (5141531188152535875584 : Int) * 1 * 5150832618420190863225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2)) = N3.frac (5141531188152535875584) (5150832618420190863225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1340304088046582730793717342413113345399733837945188873287433712424439500104188058006964638914388151845293953063920667849282863666544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5150832618420190863225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1337883752163829493731120959306935964139082827749676914206714364311470689339878232192591927288983765505747343662263570513318746521600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5141531188152535875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * 5150832618420190863225 * (1337883752163829493731120959306935964139082827749676914206714364311470689339878232192591927288983765505747343662263570513318746521600000000000 : Int) = (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * 1340304088046582730793717342413113345399733837945188873287433712424439500104188058006964638914388151845293953063920667849282863666544189453125 * (5141531188152535875584 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))) = N3.frac (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989) (1337883752163829493731120959306935964139082827749676914206714364311470689339878232192591927288983765505747343662263570513318746521600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1337883752163829493731120959306935964139082827749676914206714364311470689339878232192591927288983765505747343662263570513318746521600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * (668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 : Int) = (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * 1 * 1337883752163829493731120959306935964139082827749676914206714364311470689339878232192591927288983765505747343662263570513318746521600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2)))) = N3.frac (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989) (668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G015082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G015082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G015082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G015082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197106015905 : Int) * 34359738368 - (37409562997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS001G015082F03LogUp - q11EdgeS001G015082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197106015904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37409562997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1197106015904 : Int) = (1 : Int) * 1099511627776 * (37409562997 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G015082F03LogUp - q11EdgeS001G015082F03LogDown) / q11EdgeS001G015082F03LogDown) = N3.frac (1) (1197106015904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (51508524458307435508648156933317034619354688868362561196958503025991621539585311939414789200625874971971272730997147464762771741081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((567967051452069408939196296606558935811516816419669153920384218499221516262807105851009717404064211721659157205048532552 : Int) * 668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 - (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * 6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875) * (51508524458307435508648156933317034619354688868362561196958503025991621539585311939414789200625874971971272730997147464762771741081600000000000 : Int) = (4380330463325776204969399800708012114529685035469419174830695253216973930380938466779559762122065304492427129409858099989405343277535129998399 : Int) * 6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 * 668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) = N3.frac (4380330463325776204969399800708012114529685035469419174830695253216973930380938466779559762122065304492427129409858099989405343277535129998399) (51508524458307435508648156933317034619354688868362561196958503025991621539585311939414789200625874971971272730997147464762771741081600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G015082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (51508524458307435508648156933317034619354688868362561196958503025991621539585311939414789200625874971971272730997147464762771741081600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4380330463325776204969399800708012114529685035469419174830695253216973930380938466779559762122065304492427129409858099989405343277535129998399 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 51508524458307435508648156933317034619354688868362561196958503025991621539585311939414789200625874971971272730997147464762771741081600000000000) * (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 : Int) = (357217330036561898459621922291694511998896423848322718959769432731450007969384905759904915477702842085969119254105014502303105606160893974122657443803 : Int) * 51508524458307435508648156933317034619354688868362561196958503025991621539585311939414789200625874971971272730997147464762771741081600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogK : Rat) * L2.lo)) = N3.frac (357217330036561898459621922291694511998896423848322718959769432731450007969384905759904915477702842085969119254105014502303105606160893974122657443803) (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((567967051452069408939196296606558935811516816419669153920384218499221516262807105851009717404064211721659157205048532552 : Int) * 668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 + (1975028079352324576387052183366101863106879458089706759071293258812599934011442202783532123058261725522434180189526173233989 : Int) * 6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875) * (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 : Int) = (876066092665155301824744804193199375627144254769821218658026359806362965472020064783989919976832906631274816076432766088853818492913161606541 : Int) * 6678752894597736886957911229412743505862318976973607238420256446263739030290383140736901839497334341609170394948388671875 * 668941876081914746865560479653467982069541413874838457103357182155735344669939116096295963644491882752873671831131785256659373260800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) = N3.frac (876066092665155301824744804193199375627144254769821218658026359806362965472020064783989919976832906631274816076432766088853818492913161606541) (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197106015904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((876066092665155301824744804193199375627144254769821218658026359806362965472020064783989919976832906631274816076432766088853818492913161606541 : Int) * 1197106015904 + (1 : Int) * 10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000) * (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 : Int) = (876066092673760809402853588694728498924783920762815731943472905849612128314210846941722704668665334253575803699349489746852238378993161606541 : Int) * 10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 * 1197106015904 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogUp - q11EdgeS001G015082F03LogDown) / q11EdgeS001G015082F03LogDown)) = N3.frac (876066092673760809402853588694728498924783920762815731943472905849612128314210846941722704668665334253575803699349489746852238378993161606541) (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G015082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((876066092673760809402853588694728498924783920762815731943472905849612128314210846941722704668665334253575803699349489746852238378993161606541 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000) * (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 : Int) = (357217330036645937214118818317196792384907117897172806182393344294678327338867148500254548034185631004860771275765207321843559145755457285368985292837 : Int) * 10301704891661487101729631386663406923870937773672512239391700605198324307917062387882957840125174994394254546199429492952554348216320000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogUp - q11EdgeS001G015082F03LogDown) / q11EdgeS001G015082F03LogDown)) + ((q11EdgeS001G015082F03LogK : Rat) * L2.hi)) = N3.frac (357217330036645937214118818317196792384907117897172806182393344294678327338867148500254548034185631004860771275765207321843559145755457285368985292837) (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904120364933 : Int) * 100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 ≤ (357217330036561898459621922291694511998896423848322718959769432731450007969384905759904915477702842085969119254105014502303105606160893974122657443803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78858418492373421288581641395807513367360689833547449009821448908774491505246226082204887558126967852694611737686317719847308948552707518679773872128 rfl
  have hInt114 : (357217330036561898459621922291694511998896423848322718959769432731450007969384905759904915477702842085969119254105014502303105606160893974122657443803 : Int) * 1099511627776 < ((3904120364933 : Int)+1) * 100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21744168340258288689246790114577319873566436862473178327988127313865394314256336299464622599345444201936780315042485922267479608247292481320226127871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogK : Rat) * L2.lo))) = N3.frac (3904120364933) 1099511627776 := root129_rdn_cert (3904120364933 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904120364935 : Int)-1) * 100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 < (357217330036645937214118818317196792384907117897172806182393344294678327338867148500254548034185631004860771275765207321843559145755457285368985292837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70657419412891500250190325107998512721109026284322718417450048166345299454727071242410882939430107911423036639908605678651693820091168112613903040511 rfl
  have hInt118 : (357217330036645937214118818317196792384907117897172806182393344294678327338867148500254548034185631004860771275765207321843559145755457285368985292837 : Int) * 1099511627776 ≤ (3904120364935 : Int) * 100602586832631709977828431510384833240927126696020627337809576222639885819502562381669510157472412054631392052728803642114788556800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29945167419740209727638106402386320519818100411697908920359528056294586364775491139258627218042304143208355412820197963463094736708831887386096959488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogUp - q11EdgeS001G015082F03LogDown) / q11EdgeS001G015082F03LogDown)) + ((q11EdgeS001G015082F03LogK : Rat) * L2.hi))) = N3.frac (3904120364935) 1099511627776 := root129_rup_cert (3904120364935 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G015082F03LogPositive.lo = N3.frac (3904120364933) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G015082F03LogPositive.hi = N3.frac (3904120364935) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904120364933 : Int) * 1099511627776 = (3904120364933 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogK : Rat) * L2.lo))) = q11EdgeS001G015082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904120364935 : Int) * 1099511627776 = (3904120364935 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082F03LogY * q11EdgeS001G015082F03LogP6) / ((1 : Rat) - (q11EdgeS001G015082F03LogY ^ 2))))) + ((q11EdgeS001G015082F03LogUp - q11EdgeS001G015082F03LogDown) / q11EdgeS001G015082F03LogDown)) + ((q11EdgeS001G015082F03LogK : Rat) * L2.hi))) = q11EdgeS001G015082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G015082F03LogValue : QI := ⟨((3904120364933 : Rat) / 1099511627776), ((3904120364935 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G015082F03LogValue_exact : logI q11EdgeS001G015082F03LogArgument = q11EdgeS001G015082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082F03LogArgument q11EdgeS001G015082F03LogK q11EdgeS001G015082F03LogPositive q11EdgeS001G015082F03LogValue q11EdgeS001G015082F03LogK_exact q11EdgeS001G015082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03LogArgument = N3.frac (874172540104035580676643794654009717161589481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (874172540104035580676643794654009717161589481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874172540104035580676643794654009717161589480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F03LogPositive.lo = N3.frac (3904120364933) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G015082F03LogPositive.hi = N3.frac (3904120364935) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G015082F03LogValue.lo = N3.frac (3904120364933) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G015082F03LogValue.hi = N3.frac (3904120364935) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904120364933 : Int) * 1099511627776 = (3904120364933 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G015082F03LogPositive.lo = q11EdgeS001G015082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904120364935 : Int) * 1099511627776 = (3904120364935 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G015082F03LogPositive.hi = q11EdgeS001G015082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082F03AtanMagnitude : Rat := ((9854128807143705557647 : Rat) / 162565943550000000000)
def q11EdgeS001G015082F03AtanReduced : Rat := ((162565943550000000000 : Rat) / 9854128807143705557647)
def q11EdgeS001G015082F03AtanRatio : Rat := ((162565943550000000000 : Rat) / 9854128807143705557647)
def q11EdgeS001G015082F03AtanDown : Rat := ((18138908949 : Rat) / 1099511627776)
def q11EdgeS001G015082F03AtanUp : Rat := ((9069454475 : Rat) / 549755813888)
def q11EdgeS001G015082F03AtanIndex : Nat := 0
theorem q11EdgeS001G015082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082F03AtanArgument = q11EdgeS001G015082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082F03AtanArgument = N3.frac (9854128807143705557647) (162565943550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt5 : (0 : Int) * 162565943550000000000 ≤ (9854128807143705557647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9854128807143705557647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082F03AtanMagnitude = N3.frac (9854128807143705557647) (162565943550000000000) := rfl
  have hInt8 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9854128807143705557647 : Int) * 162565943550000000000 = (9854128807143705557647 : Int) * 162565943550000000000 := rfl
  have hBridge11 : q11EdgeS001G015082F03AtanArgument = q11EdgeS001G015082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082F03AtanMagnitude = q11EdgeS001G015082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G015082F03AtanMagnitude = N3.frac (9854128807143705557647) (162565943550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt5 : (1 : Int) * 162565943550000000000 < (9854128807143705557647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9691562863593705557646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (162565943550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 162565943550000000000 * (9854128807143705557647 : Int) = (162565943550000000000 : Int) * 1 * (9854128807143705557647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082F03AtanMagnitude) = N3.frac (162565943550000000000) (9854128807143705557647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082F03AtanReduced = N3.frac (162565943550000000000) (9854128807143705557647) := rfl
  have hInt14 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (162565943550000000000 : Int) * 9854128807143705557647 = (162565943550000000000 : Int) * 9854128807143705557647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082F03AtanMagnitude) = q11EdgeS001G015082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082F03AtanIndex_exact : atIdx q11EdgeS001G015082F03AtanReduced = q11EdgeS001G015082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G015082F03AtanReduced = N3.frac (162565943550000000000) (9854128807143705557647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9854128807143705557647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9854128807143705557646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (162565943550000000000 : Int) * 8 < (1 : Int) * 9854128807143705557647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8553601258743705557646 rfl
  have hBridge13 : q11EdgeS001G015082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082F03AtanIndex]
theorem q11EdgeS001G015082F03AtanRatio_exact : (q11EdgeS001G015082F03AtanReduced - (q11EdgeS001G015082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082F03AtanReduced * ((q11EdgeS001G015082F03AtanIndex : Rat) / 4)) = q11EdgeS001G015082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G015082F03AtanReduced = N3.frac (162565943550000000000) (9854128807143705557647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((162565943550000000000 : Int) * 1 - (0 : Int) * 9854128807143705557647) * (9854128807143705557647 : Int) = (162565943550000000000 : Int) * 9854128807143705557647 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082F03AtanReduced - ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (162565943550000000000) (9854128807143705557647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162565943550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9854128807143705557647 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082F03AtanReduced * ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082F03AtanReduced * ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (162565943550000000000 : Int) * 1 * (9854128807143705557647 : Int) = (162565943550000000000 : Int) * 9854128807143705557647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F03AtanReduced - ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F03AtanReduced * ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (162565943550000000000) (9854128807143705557647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082F03AtanRatio = N3.frac (162565943550000000000) (9854128807143705557647) := rfl
  have hInt35 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9854128807143705557647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (162565943550000000000 : Int) * 9854128807143705557647 = (162565943550000000000 : Int) * 9854128807143705557647 := rfl
  have hBridge38 : ((q11EdgeS001G015082F03AtanReduced - ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082F03AtanReduced * ((q11EdgeS001G015082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082F03AtanDown_exact : rdn q11EdgeS001G015082F03AtanRatio = q11EdgeS001G015082F03AtanDown := by
  have hBridge1 : q11EdgeS001G015082F03AtanRatio = N3.frac (162565943550000000000) (9854128807143705557647) := rfl
  have hInt2 : 0 < (9854128807143705557647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18138908949 : Int) * 9854128807143705557647 ≤ (162565943550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9104172176175796316997 rfl
  have hInt4 : (162565943550000000000 : Int) * 1099511627776 < ((18138908949 : Int)+1) * 9854128807143705557647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749956630967909240649 rfl
  have hBridge5 : (rdn q11EdgeS001G015082F03AtanRatio) = N3.frac (18138908949) 1099511627776 := root129_rdn_cert (18138908949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18138908949 : Int) * 1099511627776 = (18138908949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082F03AtanRatio) = q11EdgeS001G015082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082F03AtanUp_exact : rup q11EdgeS001G015082F03AtanRatio = q11EdgeS001G015082F03AtanUp := by
  have hBridge1 : q11EdgeS001G015082F03AtanRatio = N3.frac (162565943550000000000) (9854128807143705557647) := rfl
  have hInt2 : 0 < (9854128807143705557647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18138908950 : Int)-1) * 9854128807143705557647 < (162565943550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9104172176175796316996 rfl
  have hInt4 : (162565943550000000000 : Int) * 1099511627776 ≤ (18138908950 : Int) * 9854128807143705557647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749956630967909240650 rfl
  have hBridge5 : (rup q11EdgeS001G015082F03AtanRatio) = N3.frac (18138908950) 1099511627776 := root129_rup_cert (18138908950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082F03AtanUp = N3.frac (9069454475) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18138908950 : Int) * 549755813888 = (9069454475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082F03AtanRatio) = q11EdgeS001G015082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082F03AtanH0 : Rat := ((142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G015082F03AtanH1 : Rat := ((117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G015082F03AtanH2 : Rat := ((19431540300550837868796723005599943306724949225370383059932445640192477811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G015082F03AtanH3 : Rat := ((16073115703841736166106203181737180103790570246615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G015082F03AtanH4 : Rat := ((13295222835600179911206527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082F03AtanP1 : Rat := ((329020017860112284601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082F03AtanP2 : Rat := ((108254172152668606742452858555551621729201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082F03AtanP3 : Rat := ((35617789655102694913589903647748950612477896653710626264333801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082F03AtanP4 : Rat := ((11718965788459611249903406388610436051122451431326795275009973418861236701376098401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082F03AtanP5 : Rat := ((3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082F03AtanP6 : Rat := ((1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082F03AtanH6_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 6 0 = q11EdgeS001G015082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082F03AtanH5_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 5 1 = q11EdgeS001G015082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-329020017860112284601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH6)) = q11EdgeS001G015082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F03AtanDown ^ 2) 5 0 q11EdgeS001G015082F03AtanH6 q11EdgeS001G015082F03AtanH5 q11EdgeS001G015082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43d2fa6bf2e8b451 : q11EdgeS001G015082F03AtanH4 = N3.frac (13295222835600179911206527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanH4_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 4 2 = q11EdgeS001G015082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH4 = N3.frac (13295222835600179911206527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43d2fa6bf2e8b451
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-329020017860112284601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-329020017860112284601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH5) = N3.frac (-329020017860112284601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-329020017860112284601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295222835600179911206527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH5)) = N3.frac (13295222835600179911206527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295222835600179911206527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295222835600179911206527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH5)) = q11EdgeS001G015082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F03AtanDown ^ 2) 4 1 q11EdgeS001G015082F03AtanH5 q11EdgeS001G015082F03AtanH4 q11EdgeS001G015082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47cba4304e14d46f : q11EdgeS001G015082F03AtanH3 = N3.frac (16073115703841736166106203181737180103790570246615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanH3_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 3 3 = q11EdgeS001G015082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH3 = N3.frac (16073115703841736166106203181737180103790570246615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47cba4304e14d46f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F03AtanH4 = N3.frac (13295222835600179911206527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43d2fa6bf2e8b451
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-329020017860112284601 : Int) * (13295222835600179911206527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-486043828313704876332854020276158917812532303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH4) = N3.frac (-486043828313704876332854020276158917812532303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-486043828313704876332854020276158917812532303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073115703841736166106203181737180103790570246615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH4)) = N3.frac (16073115703841736166106203181737180103790570246615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073115703841736166106203181737180103790570246615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073115703841736166106203181737180103790570246615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH4)) = q11EdgeS001G015082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F03AtanDown ^ 2) 3 2 q11EdgeS001G015082F03AtanH4 q11EdgeS001G015082F03AtanH3 q11EdgeS001G015082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_850829f079bf8c5c : q11EdgeS001G015082F03AtanH2 = N3.frac (19431540300550837868796723005599943306724949225370383059932445640192477811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanH2_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 2 4 = q11EdgeS001G015082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH2 = N3.frac (19431540300550837868796723005599943306724949225370383059932445640192477811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_850829f079bf8c5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F03AtanH3 = N3.frac (16073115703841736166106203181737180103790570246615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_47cba4304e14d46f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-329020017860112284601 : Int) * (16073115703841736166106203181737180103790570246615 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-755482402277951323909900514432073475474728052285095881044514805267945 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH3) = N3.frac (-755482402277951323909900514432073475474728052285095881044514805267945) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-755482402277951323909900514432073475474728052285095881044514805267945 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19431540300550837868796723005599943306724949225370383059932445640192477811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH3)) = N3.frac (19431540300550837868796723005599943306724949225370383059932445640192477811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19431540300550837868796723005599943306724949225370383059932445640192477811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19431540300550837868796723005599943306724949225370383059932445640192477811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH3)) = q11EdgeS001G015082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F03AtanDown ^ 2) 2 3 q11EdgeS001G015082F03AtanH3 q11EdgeS001G015082F03AtanH2 q11EdgeS001G015082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0776bb08a35b9fa : q11EdgeS001G015082F03AtanH1 = N3.frac (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanH1_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 1 5 = q11EdgeS001G015082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH1 = N3.frac (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0776bb08a35b9fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F03AtanH2 = N3.frac (19431540300550837868796723005599943306724949225370383059932445640192477811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_850829f079bf8c5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-329020017860112284601 : Int) * (19431540300550837868796723005599943306724949225370383059932445640192477811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-6393365736736728306178924910922279757186421562638774831034530687468709856958536906394209488411 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH2) = N3.frac (-6393365736736728306178924910922279757186421562638774831034530687468709856958536906394209488411) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-6393365736736728306178924910922279757186421562638774831034530687468709856958536906394209488411 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH2)) = N3.frac (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH2)) = q11EdgeS001G015082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F03AtanDown ^ 2) 1 4 q11EdgeS001G015082F03AtanH2 q11EdgeS001G015082F03AtanH1 q11EdgeS001G015082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ad8a70a2a146c54 : q11EdgeS001G015082F03AtanH0 = N3.frac (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanH0_exact : hsum (-q11EdgeS001G015082F03AtanDown ^ 2) 0 6 = q11EdgeS001G015082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge8 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (-329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082F03AtanH0 = N3.frac (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ad8a70a2a146c54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082F03AtanH1 = N3.frac (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0776bb08a35b9fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-329020017860112284601 : Int) * (117460106878439844346807657064592599463877189464927986022594184838159678788364354640543732153046447 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-12882242154331658465718846111600665217541980637951854689633279967129239763169658711042037429369944732245799703745287549 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH1) = N3.frac (-12882242154331658465718846111600665217541980637951854689633279967129239763169658711042037429369944732245799703745287549) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-12882242154331658465718846111600665217541980637951854689633279967129239763169658711042037429369944732245799703745287549 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH1)) = N3.frac (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082F03AtanDown ^ 2)) * q11EdgeS001G015082F03AtanH1)) = q11EdgeS001G015082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082F03AtanDown ^ 2) 0 5 q11EdgeS001G015082F03AtanH1 q11EdgeS001G015082F03AtanH0 q11EdgeS001G015082F03AtanH1_exact hBridge33
theorem q11EdgeS001G015082F03AtanP0_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aae83777b0912c38 : q11EdgeS001G015082F03AtanP1 = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanP1_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP1 = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aae83777b0912c38
  have hBridge2 : q11EdgeS001G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge10 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (329020017860112284601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03AtanP0 * (q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329020017860112284601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (329020017860112284601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F03AtanP0 * (q11EdgeS001G015082F03AtanDown ^ 2)) = q11EdgeS001G015082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03AtanDown ^ 2) 0 q11EdgeS001G015082F03AtanP0 q11EdgeS001G015082F03AtanP1 q11EdgeS001G015082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53079270dde05717 : q11EdgeS001G015082F03AtanP2 = N3.frac (108254172152668606742452858555551621729201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanP2_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP2 = N3.frac (108254172152668606742452858555551621729201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53079270dde05717
  have hBridge2 : q11EdgeS001G015082F03AtanP1 = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aae83777b0912c38
  have hBridge3 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge10 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329020017860112284601 : Int) * (329020017860112284601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (108254172152668606742452858555551621729201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03AtanP1 * (q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (108254172152668606742452858555551621729201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108254172152668606742452858555551621729201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (108254172152668606742452858555551621729201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F03AtanP1 * (q11EdgeS001G015082F03AtanDown ^ 2)) = q11EdgeS001G015082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03AtanDown ^ 2) 1 q11EdgeS001G015082F03AtanP1 q11EdgeS001G015082F03AtanP2 q11EdgeS001G015082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5f7b47ba35e2f4a8 : q11EdgeS001G015082F03AtanP3 = N3.frac (35617789655102694913589903647748950612477896653710626264333801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanP3_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP3 = N3.frac (35617789655102694913589903647748950612477896653710626264333801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f7b47ba35e2f4a8
  have hBridge2 : q11EdgeS001G015082F03AtanP2 = N3.frac (108254172152668606742452858555551621729201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53079270dde05717
  have hBridge3 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge10 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108254172152668606742452858555551621729201 : Int) * (329020017860112284601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (35617789655102694913589903647748950612477896653710626264333801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03AtanP2 * (q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (35617789655102694913589903647748950612477896653710626264333801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35617789655102694913589903647748950612477896653710626264333801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (35617789655102694913589903647748950612477896653710626264333801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F03AtanP2 * (q11EdgeS001G015082F03AtanDown ^ 2)) = q11EdgeS001G015082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03AtanDown ^ 2) 2 q11EdgeS001G015082F03AtanP2 q11EdgeS001G015082F03AtanP3 q11EdgeS001G015082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b98438589406e139 : q11EdgeS001G015082F03AtanP4 = N3.frac (11718965788459611249903406388610436051122451431326795275009973418861236701376098401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanP4_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP4 = N3.frac (11718965788459611249903406388610436051122451431326795275009973418861236701376098401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b98438589406e139
  have hBridge2 : q11EdgeS001G015082F03AtanP3 = N3.frac (35617789655102694913589903647748950612477896653710626264333801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f7b47ba35e2f4a8
  have hBridge3 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge10 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35617789655102694913589903647748950612477896653710626264333801 : Int) * (329020017860112284601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11718965788459611249903406388610436051122451431326795275009973418861236701376098401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03AtanP3 * (q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (11718965788459611249903406388610436051122451431326795275009973418861236701376098401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11718965788459611249903406388610436051122451431326795275009973418861236701376098401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11718965788459611249903406388610436051122451431326795275009973418861236701376098401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F03AtanP3 * (q11EdgeS001G015082F03AtanDown ^ 2)) = q11EdgeS001G015082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03AtanDown ^ 2) 3 q11EdgeS001G015082F03AtanP3 q11EdgeS001G015082F03AtanP4 q11EdgeS001G015082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b6ea3dbc34ae7da : q11EdgeS001G015082F03AtanP5 = N3.frac (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanP5_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP5 = N3.frac (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b6ea3dbc34ae7da
  have hBridge2 : q11EdgeS001G015082F03AtanP4 = N3.frac (11718965788459611249903406388610436051122451431326795275009973418861236701376098401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b98438589406e139
  have hBridge3 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge10 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11718965788459611249903406388610436051122451431326795275009973418861236701376098401 : Int) * (329020017860112284601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03AtanP4 * (q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F03AtanP4 * (q11EdgeS001G015082F03AtanDown ^ 2)) = q11EdgeS001G015082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03AtanDown ^ 2) 4 q11EdgeS001G015082F03AtanP4 q11EdgeS001G015082F03AtanP5 q11EdgeS001G015082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0267aeb06c4d4a60 : q11EdgeS001G015082F03AtanP6 = N3.frac (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanP6_exact : (q11EdgeS001G015082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G015082F03AtanP6 = N3.frac (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0267aeb06c4d4a60
  have hBridge2 : q11EdgeS001G015082F03AtanP5 = N3.frac (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b6ea3dbc34ae7da
  have hBridge3 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18138908949 : Int) * (18138908949 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (329020017860112284601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082F03AtanDown ^ 2) = (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanDown) := pow_two q11EdgeS001G015082F03AtanDown
  have hBridge10 : (q11EdgeS001G015082F03AtanDown ^ 2) = N3.frac (329020017860112284601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3855774333021026134729565531109254285397582816738561044941453474059912540484808822311518013219893023001 : Int) * (329020017860112284601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082F03AtanP5 * (q11EdgeS001G015082F03AtanDown ^ 2)) = N3.frac (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082F03AtanP5 * (q11EdgeS001G015082F03AtanDown ^ 2)) = q11EdgeS001G015082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082F03AtanDown ^ 2) 5 q11EdgeS001G015082F03AtanP5 q11EdgeS001G015082F03AtanP6 q11EdgeS001G015082F03AtanP5_exact hBridge19
def q11EdgeS001G015082F03AtanSeries : QI := ⟨((40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Rat) / (715 * 2 ^ 520)), ((40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G015082F03AtanShifted : QI := ⟨((40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Rat) / (715 * 2 ^ 520)), ((40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G015082F03AtanPositive : QI := ⟨((72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489 : Rat) / (13637542724609375 * 2 ^ 520)), ((72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G015082F03AtanValue : QI := ⟨((1708971562515 : Rat) / 1099511627776), ((1708971562517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8db4b710e0b2291d : q11EdgeS001G015082F03AtanSeries.lo = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eda0a32c86c6fef1 : q11EdgeS001G015082F03AtanSeries.hi = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanSeries_exact : atser q11EdgeS001G015082F03AtanRatio = q11EdgeS001G015082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082F03AtanRatio q11EdgeS001G015082F03AtanDown q11EdgeS001G015082F03AtanUp q11EdgeS001G015082F03AtanH0 q11EdgeS001G015082F03AtanP6 q11EdgeS001G015082F03AtanSeries
    q11EdgeS001G015082F03AtanDown_exact q11EdgeS001G015082F03AtanUp_exact q11EdgeS001G015082F03AtanH0_exact q11EdgeS001G015082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03AtanDown = N3.frac (18138908949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082F03AtanUp = N3.frac (9069454475) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082F03AtanH0 = N3.frac (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ad8a70a2a146c54
  have hBridge7 : q11EdgeS001G015082F03AtanP6 = N3.frac (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0267aeb06c4d4a60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18138908949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18138908949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (18138908949 : Int) * (142010861052625640772609835614054052422916276624969341350996631329768489971163096045919452392978210784242428658797366848131 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (2575922078402666795357151821305183961663751182750415902682228546096391432836147034805874869944171932356303297384553625099199319824319 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanH0) = N3.frac (2575922078402666795357151821305183961663751182750415902682228546096391432836147034805874869944171932356303297384553625099199319824319) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18138908949 : Int) * (1268626939915140550686777724359755912101358191268993869670279230137796864952044652905324456298495447232897119211210351107601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) = N3.frac (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) / (13 : Rat)) = N3.frac (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2575922078402666795357151821305183961663751182750415902682228546096391432836147034805874869944171932356303297384553625099199319824319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanH0) - ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) / (13 : Rat))) = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2575922078402666795357151821305183961663751182750415902682228546096391432836147034805874869944171932356303297384553625099199319824319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23011508553369228235445180560363031809470983490663606568788367606875314056822787210431988630101338483048554842856543258827095840821349 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (40483283228652719370726150612047454030347071743661600175973647933419859766246204884028854318994400413563934155939785875150320191767902419298085972735180998067 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanH0) + ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) / (13 : Rat))) = N3.frac (40483283228652719370726150612047454030347071743661600175973647933419859766246204884028854318994400413563934155939785875150320191767902419298085972735180998067) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9069454475 : Int) * 1099511627776 - (18138908949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082F03AtanUp - q11EdgeS001G015082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((40483283228652719370726150612047454030347071743661600175973647933419859766246204884028854318994400413563934155939785875150320191767902419298085972735180998067 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanH0) + ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F03AtanUp - q11EdgeS001G015082F03AtanDown)) = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082F03AtanSeries.lo = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8db4b710e0b2291d
  have hBridge52 : q11EdgeS001G015082F03AtanSeries.hi = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eda0a32c86c6fef1
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanH0) - ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) / (13 : Rat))) = q11EdgeS001G015082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanH0) + ((q11EdgeS001G015082F03AtanDown * q11EdgeS001G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G015082F03AtanUp - q11EdgeS001G015082F03AtanDown)) = q11EdgeS001G015082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7711853240211786 : q11EdgeS001G015082F03AtanShifted.lo = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_383afd44824b457a : q11EdgeS001G015082F03AtanShifted.hi = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanShifted_exact : atanS q11EdgeS001G015082F03AtanReduced = q11EdgeS001G015082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082F03AtanReduced q11EdgeS001G015082F03AtanRatio q11EdgeS001G015082F03AtanIndex q11EdgeS001G015082F03AtanSeries q11EdgeS001G015082F03AtanShifted
    q11EdgeS001G015082F03AtanIndex_exact q11EdgeS001G015082F03AtanRatio_exact q11EdgeS001G015082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03AtanSeries.lo = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8db4b710e0b2291d
  have hBridge5 : q11EdgeS001G015082F03AtanSeries.hi = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eda0a32c86c6fef1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082F03AtanSeries.lo) = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082F03AtanSeries.hi) = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082F03AtanShifted.lo = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7711853240211786
  have hBridge17 : q11EdgeS001G015082F03AtanShifted.hi = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_383afd44824b457a
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082F03AtanSeries.lo) = q11EdgeS001G015082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082F03AtanSeries.hi) = q11EdgeS001G015082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_47d2aaac0485dd52 : q11EdgeS001G015082F03AtanPositive.lo = N3.frac (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_caa55fb536859282 : q11EdgeS001G015082F03AtanPositive.hi = N3.frac (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082F03AtanPositive_exact : atanP q11EdgeS001G015082F03AtanMagnitude = q11EdgeS001G015082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082F03AtanMagnitude q11EdgeS001G015082F03AtanReduced q11EdgeS001G015082F03AtanShifted q11EdgeS001G015082F03AtanPositive
    q11EdgeS001G015082F03AtanReduced_exact q11EdgeS001G015082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03AtanMagnitude = N3.frac (9854128807143705557647) (162565943550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt7 : (1 : Int) * 162565943550000000000 < (9854128807143705557647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9691562863593705557646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082F03AtanShifted.lo = N3.frac (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7711853240211786
  have hBridge24 : q11EdgeS001G015082F03AtanShifted.hi = N3.frac (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_383afd44824b457a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (40483283230884769584202085057485296049649185652271847847979102306284156992378345677284986737380419277254330915319062130902125927138147721908777096729178473907 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F03AtanShifted.hi) = N3.frac (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (40483283228652719370723619346106583415241172773799960242474606125235886769523638163592098034448149906970786637190474727917184850735188199539614992192690649677 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F03AtanShifted.lo) = N3.frac (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082F03AtanPositive.lo = N3.frac (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47d2aaac0485dd52
  have hBridge46 : q11EdgeS001G015082F03AtanPositive.hi = N3.frac (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caa55fb536859282
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082F03AtanShifted.hi) = q11EdgeS001G015082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082F03AtanShifted.lo) = q11EdgeS001G015082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082F03AtanValue_exact : atanI q11EdgeS001G015082F03AtanArgument = q11EdgeS001G015082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082F03AtanArgument q11EdgeS001G015082F03AtanMagnitude q11EdgeS001G015082F03AtanPositive q11EdgeS001G015082F03AtanValue
    q11EdgeS001G015082F03AtanMagnitude_exact q11EdgeS001G015082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03AtanArgument = N3.frac (9854128807143705557647) (162565943550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (162565943550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162565943549999999999 rfl
  have hInt7 : (0 : Int) * 162565943550000000000 ≤ (9854128807143705557647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9854128807143705557647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082F03AtanPositive.lo = N3.frac (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47d2aaac0485dd52
  have hBridge10 : q11EdgeS001G015082F03AtanPositive.hi = N3.frac (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caa55fb536859282
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1708971562515 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37968069718619792998834047041407101155001830145556943073793817196680753177956685747709517742211876335688987269365407604941352306197266392635184746722440629843059503964094464 rfl
  have hInt13 : (72756010836366986412359759667019407142943267436836397627940922378187258329889188924876701033364736278551469090570766857388260603674430577794556236560319928622123909581062489 : Int) * 1099511627776 < ((1708971562515 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8841415974295035742354565623227566721696151112858883415817249367093960110630160387121244578048553111568692313658701410490454462408894728027413197805636170156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G015082F03AtanPositive.lo) = N3.frac (1708971562515) 1099511627776 := root129_rdn_cert (1708971562515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1708971562517 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37968069976010746541009167060275566159072771571077443501829801990271214360327638518606007348489328633233098008763526160353134421193948548875905880001580498188546876477800447 rfl
  have hInt17 : (72756010836409559391824277098829064764325754935250053442710163935881777919163544068366291623713086413657605787115622688916101375025581692374911263913339286781093332409171623 : Int) * 1099511627776 ≤ (1708971562517 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8841415716904082200179445604359101717625209687338382987781264573503498928259207616224754971771100814024581574260582855078672347412212571786692064526496301811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G015082F03AtanPositive.hi) = N3.frac (1708971562517) 1099511627776 := root129_rup_cert (1708971562517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082F03AtanValue.lo = N3.frac (1708971562515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082F03AtanValue.hi = N3.frac (1708971562517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708971562515 : Int) * 1099511627776 = (1708971562515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082F03AtanPositive.lo) = q11EdgeS001G015082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708971562517 : Int) * 1099511627776 = (1708971562517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082F03AtanPositive.hi) = q11EdgeS001G015082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082F03 : EV := ⟨⟨((5197936092757 : Rat) / 1099511627776), ((1299484023191 : Rat) / 274877906944)⟩, ⟨((3904120364933 : Rat) / 2199023255552), ((3904120364935 : Rat) / 2199023255552)⟩, ⟨((1708971562515 : Rat) / 1099511627776), ((1708971562517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082F03AtU_exact : edge q11EdgeS001G015082F03U q11EdgeS001G015082Y = q11EdgeS001G015082F03 := by
  refine q11Edge082_exact q11EdgeS001G015082F03U q11EdgeS001G015082Y q11EdgeS001G015082F03LogArgument q11EdgeS001G015082F03AtanArgument q11EdgeS001G015082F03LogValue q11EdgeS001G015082F03AtanValue q11EdgeS001G015082F03
    q11EdgeS001G015082F03LogArgument_exact q11EdgeS001G015082F03AtanArgument_exact q11EdgeS001G015082F03LogValue_exact q11EdgeS001G015082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082F03U = N3.frac (29562386421431116672941) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (29562386421431116672941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29562386421431116672941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082F03LogValue.lo = N3.frac (3904120364933) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G015082F03LogValue.hi = N3.frac (3904120364935) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904120364933 : Int) * (2199023255552 : Int) = (3904120364933 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) = N3.frac (3904120364933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904120364935 : Int) * (2199023255552 : Int) = (3904120364935 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) = N3.frac (3904120364935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082F03AtanValue.lo = N3.frac (1708971562515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082F03AtanValue.hi = N3.frac (1708971562517) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904120364933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705097109381 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705097109381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29562386421431116672941 : Int) * (1705097109381 : Int) * (11015063870864074645962584227840000 : Int) = (50406739633586321908238653079959521 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) - (1 : Rat))) = N3.frac (50406739633586321908238653079959521) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1708971562515 : Int) * (8605518649112558317158268928 : Int) = (1302283943251728684507421875 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.lo) = N3.frac (1302283943251728684507421875) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50406739633586321908238653079959521 : Int) * 8605518649112558317158268928 + (1302283943251728684507421875 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (52073663080948534624408153079959521 : Int) * 11015063870864074645962584227840000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.lo)) = N3.frac (52073663080948534624408153079959521) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904120364935 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705097109383 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705097109383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29562386421431116672941 : Int) * (1705097109383 : Int) * (11015063870864074645962584227840000 : Int) = (50406739633645446681081515313305403 : Int) * 5009071115120639045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) - (1 : Rat))) = N3.frac (50406739633645446681081515313305403) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1708971562517 : Int) * (8605518649112558317158268928 : Int) = (1302283943253252740228203125 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.hi) = N3.frac (1302283943253252740228203125) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11015063870864074645962584227840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50406739633645446681081515313305403 : Int) * 8605518649112558317158268928 + (1302283943253252740228203125 : Int) * 11015063870864074645962584227840000) * (11015063870864074645962584227840000 : Int) = (52073663081009610188573615313305403 : Int) * 11015063870864074645962584227840000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.hi)) = N3.frac (52073663081009610188573615313305403) (11015063870864074645962584227840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5197936092757 : Int) * 11015063870864074645962584227840000 ≤ (52073663080948534624408153079959521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4714380289762027078917357144375296 rfl
  have hInt80 : (52073663080948534624408153079959521 : Int) * 1099511627776 < ((5197936092757 : Int)+1) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6300683581102047567045227083464703 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.lo))) = N3.frac (5197936092757) 1099511627776 := root129_rdn_cert (5197936092757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11015063870864074645962584227840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5197936092764 : Int)-1) * 11015063870864074645962584227840000 < (52073663081009610188573615313305403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5777290037482494388724916423753727 rfl
  have hInt84 : (52073663081009610188573615313305403 : Int) * 1099511627776 ≤ (5197936092764 : Int) * 11015063870864074645962584227840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5237773833381580257237667804086272 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.hi))) = N3.frac (5197936092764) 1099511627776 := root129_rup_cert (5197936092764 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082F03.g.lo = N3.frac (5197936092757) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5197936092757 : Int) * 1099511627776 = (5197936092757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.lo))) = q11EdgeS001G015082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082F03.g.hi = N3.frac (1299484023191) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5197936092764 : Int) * 274877906944 = (1299484023191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082F03AtanValue.hi))) = q11EdgeS001G015082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082F03.l.lo = N3.frac (3904120364933) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904120364933 : Int) * 2199023255552 = (3904120364933 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.lo) = q11EdgeS001G015082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082F03.l.hi = N3.frac (3904120364935) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904120364935 : Int) * 2199023255552 = (3904120364935 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082F03LogValue.hi) = q11EdgeS001G015082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082F03.a.lo = N3.frac (1708971562515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708971562515 : Int) * 1099511627776 = (1708971562515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082F03AtanValue.lo = q11EdgeS001G015082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082F03.a.hi = N3.frac (1708971562517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708971562517 : Int) * 1099511627776 = (1708971562517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082F03AtanValue.hi = q11EdgeS001G015082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082F03_exact : edge (q11EdgeS001G015082X + frequencyEdge 3) q11EdgeS001G015082Y = q11EdgeS001G015082F03 := by
  rw [q11EdgeS001G015082F03U_exact]
  exact q11EdgeS001G015082F03AtU_exact

end Li2Lean.P0.Q11Data
end
