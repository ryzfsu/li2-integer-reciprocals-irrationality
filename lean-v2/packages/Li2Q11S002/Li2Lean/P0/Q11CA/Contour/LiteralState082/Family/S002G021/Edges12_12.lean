/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082F03U : Rat := ((29633919669244117751421 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082F03LogArgument : Rat := ((878966969363898633037055742675856845147519241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082F03AtanArgument : Rat := ((29633919669244117751421 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082F03U_exact : q11EdgeS002G021082X + frequencyEdge 3 = q11EdgeS002G021082F03U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 2 + (7 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (29633919669244117751421 : Int) * 5030425598317546645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G021082X + frequencyEdge 3) = N3.frac (29633919669244117751421) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082F03U = N3.frac (29633919669244117751421) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29633919669244117751421 : Int) * 5030425598317546645000 = (29633919669244117751421 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X + frequencyEdge 3) = q11EdgeS002G021082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082F03LogArgument_exact : q11EdgeS002G021082F03U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082F03LogArgument := by
  have hBridge1 : q11EdgeS002G021082F03U = N3.frac (29633919669244117751421) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29633919669244117751421 : Int) * (29633919669244117751421 : Int) * (25305181700208447147234873291750756025000000 : Int) = (878169194963213401231833242675856845147519241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082F03U * q11EdgeS002G021082F03U) = N3.frac (878169194963213401231833242675856845147519241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03U ^ 2) = (q11EdgeS002G021082F03U * q11EdgeS002G021082F03U) := pow_two q11EdgeS002G021082F03U
  have hBridge8 : (q11EdgeS002G021082F03U ^ 2) = N3.frac (878169194963213401231833242675856845147519241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((878169194963213401231833242675856845147519241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (878966969363898633037055742675856845147519241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082F03U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (878966969363898633037055742675856845147519241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082F03LogArgument = N3.frac (878966969363898633037055742675856845147519241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (878966969363898633037055742675856845147519241 : Int) * 25305181700208447147234873291750756025000000 = (878966969363898633037055742675856845147519241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082F03U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082F03AtanArgument_exact : q11EdgeS002G021082F03U / q11EdgeS002G021082Y = q11EdgeS002G021082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G021082F03U = N3.frac (29633919669244117751421) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29633919669244117751421 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (29633919669244117751421 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082F03U / q11EdgeS002G021082Y) = N3.frac (29633919669244117751421) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082F03AtanArgument = N3.frac (29633919669244117751421) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29633919669244117751421 : Int) * 893182176650000000000 = (29633919669244117751421 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082F03U / q11EdgeS002G021082Y) = q11EdgeS002G021082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082F03LogK : Int := 5
def q11EdgeS002G021082F03LogDown : Rat := ((1193473947717 : Rat) / 1099511627776)
def q11EdgeS002G021082F03LogUp : Rat := ((596736973859 : Rat) / 549755813888)
def q11EdgeS002G021082F03LogY : Rat := ((93962319941 : Rat) / 2292985575493)
theorem q11EdgeS002G021082F03LogK_exact : logRed q11EdgeS002G021082F03LogArgument = q11EdgeS002G021082F03LogK := by
  have hBridge1 : q11EdgeS002G021082F03LogArgument = N3.frac (878966969363898633037055742675856845147519241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10338760330533344252708966843837699870994361 : Int) * 878966969363898633037055742675856845147519241 + (-359113360353138122194018962985680581239690362 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082F03LogArgument.num = (878966969363898633037055742675856845147519241 : Int) ∧ q11EdgeS002G021082F03LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (10338760330533344252708966843837699870994361) (-359113360353138122194018962985680581239690362) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 878966969363898633037055742675856845147519241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (878966969363898633037055742675856845147519241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 878966969363898633037055742675856845147519241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (809765814406670308711515945336024192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (878966969363898633037055742675856845147519241 : Int) * 1 * (809765814406670308711515945336024192800000000 : Int) = (878966969363898633037055742675856845147519241 : Int) * 25305181700208447147234873291750756025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082F03LogArgument / pow2z (5 : Int)) = N3.frac (878966969363898633037055742675856845147519241) (809765814406670308711515945336024192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (809765814406670308711515945336024192800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809765814406670308711515945336024192799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (878966969363898633037055742675856845147519241 : Int) * 3 ≤ (4 : Int) * 809765814406670308711515945336024192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602162349534985335734896553316526235757442277 rfl
  have hBridge42 : (q11EdgeS002G021082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (809765814406670308711515945336024192800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809765814406670308711515945336024192799999999 rfl
  have hInt45 : (2 : Int) * 809765814406670308711515945336024192800000000 ≤ (878966969363898633037055742675856845147519241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017369279278355281688135337355522149842557723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G021082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 878966969363898633037055742675856845147519241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G021082F03LogDown_exact : rdn (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK) = q11EdgeS002G021082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogArgument = N3.frac (878966969363898633037055742675856845147519241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809765814406670308711515945336024192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878966969363898633037055742675856845147519241 : Int) * 1 * (809765814406670308711515945336024192800000000 : Int) = (878966969363898633037055742675856845147519241 : Int) * 25305181700208447147234873291750756025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK) = N3.frac (878966969363898633037055742675856845147519241) (809765814406670308711515945336024192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809765814406670308711515945336024192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193473947717 : Int) * 809765814406670308711515945336024192800000000 ≤ (878966969363898633037055742675856845147519241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437343904810419176201982269266519682590038016 rfl
  have hInt18 : (878966969363898633037055742675856845147519241 : Int) * 1099511627776 < ((1193473947717 : Int)+1) * 809765814406670308711515945336024192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372421909596251132509533676069504510209961983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK)) = N3.frac (1193473947717) 1099511627776 := root129_rdn_cert (1193473947717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F03LogDown = N3.frac (1193473947717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193473947717 : Int) * 1099511627776 = (1193473947717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK)) = q11EdgeS002G021082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F03LogUp_exact : rup (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK) = q11EdgeS002G021082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogArgument = N3.frac (878966969363898633037055742675856845147519241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809765814406670308711515945336024192800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878966969363898633037055742675856845147519241 : Int) * 1 * (809765814406670308711515945336024192800000000 : Int) = (878966969363898633037055742675856845147519241 : Int) * 25305181700208447147234873291750756025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK) = N3.frac (878966969363898633037055742675856845147519241) (809765814406670308711515945336024192800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809765814406670308711515945336024192800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193473947718 : Int)-1) * 809765814406670308711515945336024192800000000 < (878966969363898633037055742675856845147519241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437343904810419176201982269266519682590038015 rfl
  have hInt18 : (878966969363898633037055742675856845147519241 : Int) * 1099511627776 ≤ (1193473947718 : Int) * 809765814406670308711515945336024192800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372421909596251132509533676069504510209961984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK)) = N3.frac (1193473947718) 1099511627776 := root129_rup_cert (1193473947718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F03LogUp = N3.frac (596736973859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193473947718 : Int) * 549755813888 = (596736973859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082F03LogArgument / pow2z q11EdgeS002G021082F03LogK)) = q11EdgeS002G021082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F03LogY_exact : logCoordinate q11EdgeS002G021082F03LogDown = q11EdgeS002G021082F03LogY := by
  have hBridge1 : q11EdgeS002G021082F03LogDown = N3.frac (1193473947717) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1193473947717 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93962319941 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082F03LogDown - (1 : Rat)) = N3.frac (93962319941) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1193473947717 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292985575493 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082F03LogDown + (1 : Rat)) = N3.frac (2292985575493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93962319941 : Int) * 1099511627776 * (2292985575493 : Int) = (93962319941 : Int) * 1099511627776 * (2292985575493 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082F03LogDown - (1 : Rat)) / (q11EdgeS002G021082F03LogDown + (1 : Rat))) = N3.frac (93962319941) (2292985575493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082F03LogDown = ((q11EdgeS002G021082F03LogDown - (1 : Rat)) / (q11EdgeS002G021082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082F03LogDown = N3.frac (93962319941) (2292985575493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt23 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93962319941 : Int) * 2292985575493 = (93962319941 : Int) * 2292985575493 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082F03LogDown = q11EdgeS002G021082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082F03LogH0 : Rat := ((1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556 : Rat) / 1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255)
def q11EdgeS002G021082F03LogH1 : Rat := ((126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221 : Rat) / 378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495)
def q11EdgeS002G021082F03LogH2 : Rat := ((14406696504045055367837714809194506937732072150877673452061482532653452796576 : Rat) / 71947073807479607055539929946286158634648789448577792974672166825771651841255)
def q11EdgeS002G021082F03LogH3 : Rat := ((2740363060424873189087863976864326777466803354352255 : Rat) / 19157486380709433716808964413655559378752420094065893)
def q11EdgeS002G021082F03LogH4 : Rat := ((57915071601726862040314868 : Rat) / 520520502092477475817111851)
def q11EdgeS002G021082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F03LogP1 : Rat := ((8828917568694846243481 : Rat) / 5257782849418964402193049)
def q11EdgeS002G021082F03LogP2 : Rat := ((77949785434808515036739224050495657134997361 : Rat) / 27644280491644204497559833208738180921720663916401)
def q11EdgeS002G021082F03LogP3 : Rat := ((688212230101374532713385765545939378921776464582895519187698453641 : Rat) / 145347623853494155667757434234921532595250079694096551463984175405599296649)
def q11EdgeS002G021082F03LogP4 : Rat := ((6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321 : Rat) / 764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801)
def q11EdgeS002G021082F03LogP5 : Rat := ((53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401 : Rat) / 4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249)
def q11EdgeS002G021082F03LogP6 : Rat := ((473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881 : Rat) / 21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201)
theorem q11EdgeS002G021082F03LogH6_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 6 0 = q11EdgeS002G021082F03LogH6 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082F03LogH5_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 5 1 = q11EdgeS002G021082F03LogH5 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8828917568694846243481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5257782849418964402193049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH6)) = q11EdgeS002G021082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 5 0 q11EdgeS002G021082F03LogH6 q11EdgeS002G021082F03LogH5 q11EdgeS002G021082F03LogH6_exact hBridge32
theorem q11EdgeS002G021082F03LogH4_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 4 2 = q11EdgeS002G021082F03LogH4 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH4 = N3.frac (57915071601726862040314868) (520520502092477475817111851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57835611343608608424123539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8828917568694846243481 : Int) * (1 : Int) * (57835611343608608424123539 : Int) = (8828917568694846243481 : Int) * 5257782849418964402193049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH5) = N3.frac (8828917568694846243481) (57835611343608608424123539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57835611343608608424123539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520520502092477475817111851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57835611343608608424123539 + (8828917568694846243481 : Int) * 9) * (520520502092477475817111851 : Int) = (57915071601726862040314868 : Int) * 9 * 57835611343608608424123539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH5)) = N3.frac (57915071601726862040314868) (520520502092477475817111851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520520502092477475817111851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520520502092477475817111851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57915071601726862040314868 : Int) * 520520502092477475817111851 = (57915071601726862040314868 : Int) * 520520502092477475817111851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH5)) = q11EdgeS002G021082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 4 1 q11EdgeS002G021082F03LogH5 q11EdgeS002G021082F03LogH4 q11EdgeS002G021082F03LogH5_exact hBridge32
theorem q11EdgeS002G021082F03LogH3_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 3 3 = q11EdgeS002G021082F03LogH3 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH3 = N3.frac (2740363060424873189087863976864326777466803354352255) (19157486380709433716808964413655559378752420094065893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F03LogH4 = N3.frac (57915071601726862040314868) (520520502092477475817111851) := rfl
  have hInt19 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520520502092477475817111851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2736783768672776245258423487665079911250345727723699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8828917568694846243481 : Int) * (57915071601726862040314868 : Int) * (2736783768672776245258423487665079911250345727723699 : Int) = (511327393156706261348641314178123745208232375508 : Int) * 5257782849418964402193049 * 520520502092477475817111851 := rfl
  have hBridge23 : ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH4) = N3.frac (511327393156706261348641314178123745208232375508) (2736783768672776245258423487665079911250345727723699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2736783768672776245258423487665079911250345727723699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19157486380709433716808964413655559378752420094065893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2736783768672776245258423487665079911250345727723699 + (511327393156706261348641314178123745208232375508 : Int) * 7) * (19157486380709433716808964413655559378752420094065893 : Int) = (2740363060424873189087863976864326777466803354352255 : Int) * 7 * 2736783768672776245258423487665079911250345727723699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH4)) = N3.frac (2740363060424873189087863976864326777466803354352255) (19157486380709433716808964413655559378752420094065893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19157486380709433716808964413655559378752420094065893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19157486380709433716808964413655559378752420094065893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2740363060424873189087863976864326777466803354352255 : Int) * 19157486380709433716808964413655559378752420094065893 = (2740363060424873189087863976864326777466803354352255 : Int) * 19157486380709433716808964413655559378752420094065893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH4)) = q11EdgeS002G021082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 3 2 q11EdgeS002G021082F03LogH4 q11EdgeS002G021082F03LogH3 q11EdgeS002G021082F03LogH4_exact hBridge32
theorem q11EdgeS002G021082F03LogH2_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 2 4 = q11EdgeS002G021082F03LogH2 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH2 = N3.frac (14406696504045055367837714809194506937732072150877673452061482532653452796576) (71947073807479607055539929946286158634648789448577792974672166825771651841255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F03LogH3 = N3.frac (2740363060424873189087863976864326777466803354352255) (19157486380709433716808964413655559378752420094065893) := rfl
  have hInt19 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19157486380709433716808964413655559378752420094065893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14389414761495921411107985989257231726929757889715558594934433365154330368251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8828917568694846243481 : Int) * (2740363060424873189087863976864326777466803354352255 : Int) * (14389414761495921411107985989257231726929757889715558594934433365154330368251 : Int) = (3456348509826791345945763987455042160462852232422971425409833499824485665 : Int) * 5257782849418964402193049 * 19157486380709433716808964413655559378752420094065893 := rfl
  have hBridge23 : ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH3) = N3.frac (3456348509826791345945763987455042160462852232422971425409833499824485665) (14389414761495921411107985989257231726929757889715558594934433365154330368251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14389414761495921411107985989257231726929757889715558594934433365154330368251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71947073807479607055539929946286158634648789448577792974672166825771651841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14389414761495921411107985989257231726929757889715558594934433365154330368251 + (3456348509826791345945763987455042160462852232422971425409833499824485665 : Int) * 5) * (71947073807479607055539929946286158634648789448577792974672166825771651841255 : Int) = (14406696504045055367837714809194506937732072150877673452061482532653452796576 : Int) * 5 * 14389414761495921411107985989257231726929757889715558594934433365154330368251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH3)) = N3.frac (14406696504045055367837714809194506937732072150877673452061482532653452796576) (71947073807479607055539929946286158634648789448577792974672166825771651841255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71947073807479607055539929946286158634648789448577792974672166825771651841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71947073807479607055539929946286158634648789448577792974672166825771651841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14406696504045055367837714809194506937732072150877673452061482532653452796576 : Int) * 71947073807479607055539929946286158634648789448577792974672166825771651841255 = (14406696504045055367837714809194506937732072150877673452061482532653452796576 : Int) * 71947073807479607055539929946286158634648789448577792974672166825771651841255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH3)) = q11EdgeS002G021082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 2 3 q11EdgeS002G021082F03LogH3 q11EdgeS002G021082F03LogH2 q11EdgeS002G021082F03LogH3_exact hBridge32
theorem q11EdgeS002G021082F03LogH1_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 1 5 = q11EdgeS002G021082F03LogH1 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH1 = N3.frac (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221) (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F03LogH2 = N3.frac (14406696504045055367837714809194506937732072150877673452061482532653452796576) (71947073807479607055539929946286158634648789448577792974672166825771651841255) := rfl
  have hInt19 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71947073807479607055539929946286158634648789448577792974672166825771651841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8828917568694846243481 : Int) * (14406696504045055367837714809194506937732072150877673452061482532653452796576 : Int) * (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) = (127195535871418011347441664495385841032444779715070560871564236203987125724814526242052987659121056 : Int) * 5257782849418964402193049 * 71947073807479607055539929946286158634648789448577792974672166825771651841255 := rfl
  have hBridge23 : ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH2) = N3.frac (127195535871418011347441664495385841032444779715070560871564236203987125724814526242052987659121056) (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 + (127195535871418011347441664495385841032444779715070560871564236203987125724814526242052987659121056 : Int) * 3) * (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) = (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221 : Int) * 3 * 378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH2)) = N3.frac (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221) (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221 : Int) * 378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 = (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221 : Int) * 378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH2)) = q11EdgeS002G021082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 1 4 q11EdgeS002G021082F03LogH2 q11EdgeS002G021082F03LogH1 q11EdgeS002G021082F03LogH2_exact hBridge32
theorem q11EdgeS002G021082F03LogH0_exact : hsum (q11EdgeS002G021082F03LogY ^ 2) 0 6 = q11EdgeS002G021082F03LogH0 := by
  have hBridge1 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt2 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge6 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge8 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F03LogH0 = N3.frac (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556) (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F03LogH1 = N3.frac (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221) (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495) := rfl
  have hInt19 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8828917568694846243481 : Int) * (126221225779486974231736475482803470612659865716644354072242107260397581164898466216664383527929933221 : Int) * (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) = (1114396797826711385402185151648817979544237259003998332971214909344629668136516708867531169357058239224462494670787036582301 : Int) * 5257782849418964402193049 * 378282090730846668661167101454924254314882262810787850534111629072580782117520955071266991620812436495 := rfl
  have hBridge23 : ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH1) = N3.frac (1114396797826711385402185151648817979544237259003998332971214909344629668136516708867531169357058239224462494670787036582301) (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 + (1114396797826711385402185151648817979544237259003998332971214909344629668136516708867531169357058239224462494670787036582301 : Int) * 1) * (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) = (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556 : Int) * 1 * 1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH1)) = N3.frac (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556) (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556 : Int) * 1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 = (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556 : Int) * 1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F03LogY ^ 2) * q11EdgeS002G021082F03LogH1)) = q11EdgeS002G021082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 0 5 q11EdgeS002G021082F03LogH1 q11EdgeS002G021082F03LogH0 q11EdgeS002G021082F03LogH1_exact hBridge32
theorem q11EdgeS002G021082F03LogP0_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F03LogP0 := by
  have hBridge1 : q11EdgeS002G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082F03LogP1_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F03LogP1 := by
  have hBridge1 : q11EdgeS002G021082F03LogP1 = N3.frac (8828917568694846243481) (5257782849418964402193049) := rfl
  have hBridge2 : q11EdgeS002G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt4 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge8 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge10 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8828917568694846243481 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 1 * 5257782849418964402193049 := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogP0 * (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8828917568694846243481 : Int) * 5257782849418964402193049 = (8828917568694846243481 : Int) * 5257782849418964402193049 := rfl
  have hBridge19 : (q11EdgeS002G021082F03LogP0 * (q11EdgeS002G021082F03LogY ^ 2)) = q11EdgeS002G021082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 0 q11EdgeS002G021082F03LogP0 q11EdgeS002G021082F03LogP1 q11EdgeS002G021082F03LogP0_exact hBridge19
theorem q11EdgeS002G021082F03LogP2_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F03LogP2 := by
  have hBridge1 : q11EdgeS002G021082F03LogP2 = N3.frac (77949785434808515036739224050495657134997361) (27644280491644204497559833208738180921720663916401) := rfl
  have hBridge2 : q11EdgeS002G021082F03LogP1 = N3.frac (8828917568694846243481) (5257782849418964402193049) := rfl
  have hBridge3 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt4 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge8 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge10 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge9.trans hBridge8
  have hInt11 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27644280491644204497559833208738180921720663916401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8828917568694846243481 : Int) * (8828917568694846243481 : Int) * (27644280491644204497559833208738180921720663916401 : Int) = (77949785434808515036739224050495657134997361 : Int) * 5257782849418964402193049 * 5257782849418964402193049 := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogP1 * (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (77949785434808515036739224050495657134997361) (27644280491644204497559833208738180921720663916401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27644280491644204497559833208738180921720663916401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27644280491644204497559833208738180921720663916401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77949785434808515036739224050495657134997361 : Int) * 27644280491644204497559833208738180921720663916401 = (77949785434808515036739224050495657134997361 : Int) * 27644280491644204497559833208738180921720663916401 := rfl
  have hBridge19 : (q11EdgeS002G021082F03LogP1 * (q11EdgeS002G021082F03LogY ^ 2)) = q11EdgeS002G021082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 1 q11EdgeS002G021082F03LogP1 q11EdgeS002G021082F03LogP2 q11EdgeS002G021082F03LogP1_exact hBridge19
theorem q11EdgeS002G021082F03LogP3_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F03LogP3 := by
  have hBridge1 : q11EdgeS002G021082F03LogP3 = N3.frac (688212230101374532713385765545939378921776464582895519187698453641) (145347623853494155667757434234921532595250079694096551463984175405599296649) := rfl
  have hBridge2 : q11EdgeS002G021082F03LogP2 = N3.frac (77949785434808515036739224050495657134997361) (27644280491644204497559833208738180921720663916401) := rfl
  have hBridge3 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt4 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge8 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge10 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge9.trans hBridge8
  have hInt11 : (27644280491644204497559833208738180921720663916401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145347623853494155667757434234921532595250079694096551463984175405599296649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77949785434808515036739224050495657134997361 : Int) * (8828917568694846243481 : Int) * (145347623853494155667757434234921532595250079694096551463984175405599296649 : Int) = (688212230101374532713385765545939378921776464582895519187698453641 : Int) * 27644280491644204497559833208738180921720663916401 * 5257782849418964402193049 := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogP2 * (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (688212230101374532713385765545939378921776464582895519187698453641) (145347623853494155667757434234921532595250079694096551463984175405599296649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145347623853494155667757434234921532595250079694096551463984175405599296649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145347623853494155667757434234921532595250079694096551463984175405599296649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (688212230101374532713385765545939378921776464582895519187698453641 : Int) * 145347623853494155667757434234921532595250079694096551463984175405599296649 = (688212230101374532713385765545939378921776464582895519187698453641 : Int) * 145347623853494155667757434234921532595250079694096551463984175405599296649 := rfl
  have hBridge19 : (q11EdgeS002G021082F03LogP2 * (q11EdgeS002G021082F03LogY ^ 2)) = q11EdgeS002G021082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 2 q11EdgeS002G021082F03LogP2 q11EdgeS002G021082F03LogP3 q11EdgeS002G021082F03LogP2_exact hBridge19
theorem q11EdgeS002G021082F03LogP4_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F03LogP4 := by
  have hBridge1 : q11EdgeS002G021082F03LogP4 = N3.frac (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321) (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801) := rfl
  have hBridge2 : q11EdgeS002G021082F03LogP3 = N3.frac (688212230101374532713385765545939378921776464582895519187698453641) (145347623853494155667757434234921532595250079694096551463984175405599296649) := rfl
  have hBridge3 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt4 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge8 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge10 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge9.trans hBridge8
  have hInt11 : (145347623853494155667757434234921532595250079694096551463984175405599296649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688212230101374532713385765545939378921776464582895519187698453641 : Int) * (8828917568694846243481 : Int) * (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 : Int) = (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321 : Int) * 145347623853494155667757434234921532595250079694096551463984175405599296649 * 5257782849418964402193049 := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogP3 * (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321) (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321 : Int) * 764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 = (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321 : Int) * 764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 := rfl
  have hBridge19 : (q11EdgeS002G021082F03LogP3 * (q11EdgeS002G021082F03LogY ^ 2)) = q11EdgeS002G021082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 3 q11EdgeS002G021082F03LogP3 q11EdgeS002G021082F03LogP4 q11EdgeS002G021082F03LogP3_exact hBridge19
theorem q11EdgeS002G021082F03LogP5_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F03LogP5 := by
  have hBridge1 : q11EdgeS002G021082F03LogP5 = N3.frac (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401) (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249) := rfl
  have hBridge2 : q11EdgeS002G021082F03LogP4 = N3.frac (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321) (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801) := rfl
  have hBridge3 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt4 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge8 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge10 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge9.trans hBridge8
  have hInt11 : (764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6076169049332685715624623980060211138859894500502002650227373959870937892146641476964321 : Int) * (8828917568694846243481 : Int) * (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 : Int) = (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401 : Int) * 764206243900700340729630507989745968312893460223813839462851775904203600237416070851044427516792801 * 5257782849418964402193049 := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogP4 * (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401) (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401 : Int) * 4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 = (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401 : Int) * 4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 := rfl
  have hBridge19 : (q11EdgeS002G021082F03LogP4 * (q11EdgeS002G021082F03LogY ^ 2)) = q11EdgeS002G021082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 4 q11EdgeS002G021082F03LogP4 q11EdgeS002G021082F03LogP5 q11EdgeS002G021082F03LogP4_exact hBridge19
theorem q11EdgeS002G021082F03LogP6_exact : (q11EdgeS002G021082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F03LogP6 := by
  have hBridge1 : q11EdgeS002G021082F03LogP6 = N3.frac (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881) (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201) := rfl
  have hBridge2 : q11EdgeS002G021082F03LogP5 = N3.frac (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401) (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249) := rfl
  have hBridge3 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hInt4 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge8 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge10 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge9.trans hBridge8
  have hInt11 : (4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53645995670013210829985230390278238021717398804141226572616808559038247735142093002110115147550492042315841401 : Int) * (8828917568694846243481 : Int) * (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 : Int) = (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881 : Int) * 4018030482599988322704759747829416009600823282412066933385838160990937889733145288543836907706347243296198765516559335440249 * 5257782849418964402193049 := rfl
  have hBridge15 : (q11EdgeS002G021082F03LogP5 * (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881) (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881 : Int) * 21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 = (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881 : Int) * 21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 := rfl
  have hBridge19 : (q11EdgeS002G021082F03LogP5 * (q11EdgeS002G021082F03LogY ^ 2)) = q11EdgeS002G021082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03LogY ^ 2) 5 q11EdgeS002G021082F03LogP5 q11EdgeS002G021082F03LogP6 q11EdgeS002G021082F03LogP5_exact hBridge19
def q11EdgeS002G021082F03LogPositive : QI := ⟨((1950389665547 : Rat) / 549755813888), ((487597416387 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082F03LogPositive_exact : logPos q11EdgeS002G021082F03LogArgument q11EdgeS002G021082F03LogK = q11EdgeS002G021082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082F03LogArgument q11EdgeS002G021082F03LogK q11EdgeS002G021082F03LogDown q11EdgeS002G021082F03LogUp q11EdgeS002G021082F03LogY q11EdgeS002G021082F03LogH0 q11EdgeS002G021082F03LogP6 q11EdgeS002G021082F03LogPositive
    q11EdgeS002G021082F03LogDown_exact q11EdgeS002G021082F03LogUp_exact q11EdgeS002G021082F03LogY_exact q11EdgeS002G021082F03LogH0_exact q11EdgeS002G021082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03LogDown = N3.frac (1193473947717) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082F03LogUp = N3.frac (596736973859) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G021082F03LogY = N3.frac (93962319941) (2292985575493) := rfl
  have hBridge7 : q11EdgeS002G021082F03LogH0 = N3.frac (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556) (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255) := rfl
  have hBridge8 : q11EdgeS002G021082F03LogP6 = N3.frac (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881) (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1193473947717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193473947716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292985575493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292985575492 rfl
  have hInt15 : (0 : Int) * 2292985575493 ≤ (93962319941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93962319941 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G021082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93962319941 : Int) * (1990039485684820931124258260327209742731951762052977130358961104599858885086043434538066800483998943670842851425367658079505556 : Int) * (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) = (186988726849140233817591079483177349194391950869400540114344767486786707343906366509888322250707722396305772998763123772020394667959092196 : Int) * 2292985575493 * 1988925088886994219738856075175560924752407524793973132025989889690514255417906917829199269314641885431618388930696871042923255 := rfl
  have hBridge21 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0) = N3.frac (186988726849140233817591079483177349194391950869400540114344767486786707343906366509888322250707722396305772998763123772020394667959092196) (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (186988726849140233817591079483177349194391950869400540114344767486786707343906366509888322250707722396305772998763123772020394667959092196 : Int) * (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) = (373977453698280467635182158966354698388783901738801080228689534973573414687812733019776644501415444792611545997526247544040789335918184392 : Int) * 1 * 4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) = N3.frac (373977453698280467635182158966354698388783901738801080228689534973573414687812733019776644501415444792611545997526247544040789335918184392) (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48441456794201144180707398386572808556380358935509125198350011948914396508622340398036603449842932995674626209288060501527697622115692378791586926169073571771093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93962319941 : Int) * (473636073661107286458051132996113535569423461064918585895281261769172036700058890931583996250987602676034346984366978857222626156881 : Int) * (48441456794201144180707398386572808556380358935509125198350011948914396508622340398036603449842932995674626209288060501527697622115692378791586926169073571771093 : Int) = (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * 2292985575493 * 21125931759856823269853315372267496308978081231576404989456963456524192710874735176463270602060608509872002231815681353007450435043848592163502629201 := rfl
  have hBridge31 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) = N3.frac (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021) (48441456794201144180707398386572808556380358935509125198350011948914396508622340398036603449842932995674626209288060501527697622115692378791586926169073571771093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292985575493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93962319941 : Int) * (93962319941 : Int) * (5257782849418964402193049 : Int) = (8828917568694846243481 : Int) * 2292985575493 * 2292985575493 := rfl
  have hBridge36 : (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) = N3.frac (8828917568694846243481) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G021082F03LogY ^ 2) = (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogY) := pow_two q11EdgeS002G021082F03LogY
  have hBridge38 : (q11EdgeS002G021082F03LogY ^ 2) = N3.frac (8828917568694846243481) (5257782849418964402193049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5257782849418964402193049 - (8828917568694846243481 : Int) * 1) * (5257782849418964402193049 : Int) = (5248953931850269555949568 : Int) * 1 * 5257782849418964402193049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2)) = N3.frac (5248953931850269555949568) (5257782849418964402193049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48441456794201144180707398386572808556380358935509125198350011948914396508622340398036603449842932995674626209288060501527697622115692378791586926169073571771093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5257782849418964402193049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48360113452113374583288111876500013008143149814327967155416786492700212005609778069715816541387113734434802089947253515136013575512009157135618111533701950078976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5248953931850269555949568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * 5257782849418964402193049 * (48360113452113374583288111876500013008143149814327967155416786492700212005609778069715816541387113734434802089947253515136013575512009157135618111533701950078976 : Int) = (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * 48441456794201144180707398386572808556380358935509125198350011948914396508622340398036603449842932995674626209288060501527697622115692378791586926169073571771093 * (5248953931850269555949568 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))) = N3.frac (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021) (48360113452113374583288111876500013008143149814327967155416786492700212005609778069715816541387113734434802089947253515136013575512009157135618111533701950078976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48360113452113374583288111876500013008143149814327967155416786492700212005609778069715816541387113734434802089947253515136013575512009157135618111533701950078976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * (24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 : Int) = (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * 1 * 48360113452113374583288111876500013008143149814327967155416786492700212005609778069715816541387113734434802089947253515136013575512009157135618111533701950078976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2)))) = N3.frac (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021) (24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G021082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G021082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G021082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G021082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596736973859 : Int) * 1099511627776 - (1193473947717 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G021082F03LogUp - q11EdgeS002G021082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193473947717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193473947717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1193473947717 : Int) = (1 : Int) * 1099511627776 * (1193473947717 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G021082F03LogUp - q11EdgeS002G021082F03LogDown) / q11EdgeS002G021082F03LogDown) = N3.frac (1) (1193473947717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (147767013325901977893380341844861150858215179988224344085995736505472870017140988546353883876460625299661895274838830185137819258508916869025499785241867069685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((373977453698280467635182158966354698388783901738801080228689534973573414687812733019776644501415444792611545997526247544040789335918184392 : Int) * 24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 - (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * 4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715) * (147767013325901977893380341844861150858215179988224344085995736505472870017140988546353883876460625299661895274838830185137819258508916869025499785241867069685760 : Int) = (12117224851931736715842530132022687757253290663325761415482585367070832085239570920101789003168631477613944582255730973052811217983848366213674452583987908761493 : Int) * 4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 * 24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) = N3.frac (12117224851931736715842530132022687757253290663325761415482585367070832085239570920101789003168631477613944582255730973052811217983848366213674452583987908761493) (147767013325901977893380341844861150858215179988224344085995736505472870017140988546353883876460625299661895274838830185137819258508916869025499785241867069685760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G021082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (147767013325901977893380341844861150858215179988224344085995736505472870017140988546353883876460625299661895274838830185137819258508916869025499785241867069685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2818432108419456060283285939118598000683120345844733125419535379514176750510043879439428021935665613167989640709663966849094758196047150974760051445805875200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12117224851931736715842530132022687757253290663325761415482585367070832085239570920101789003168631477613944582255730973052811217983848366213674452583987908761493 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 147767013325901977893380341844861150858215179988224344085995736505472870017140988546353883876460625299661895274838830185137819258508916869025499785241867069685760) * (2818432108419456060283285939118598000683120345844733125419535379514176750510043879439428021935665613167989640709663966849094758196047150974760051445805875200000000000000000000 : Int) = (9999059070300976779440457908222884284092245073642855038502384766564416653636508042620171033568502012005283242788074930867385730438731384788187635519773263888375371615865324417 : Int) * 147767013325901977893380341844861150858215179988224344085995736505472870017140988546353883876460625299661895274838830185137819258508916869025499785241867069685760 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogK : Rat) * L2.lo)) = N3.frac (9999059070300976779440457908222884284092245073642855038502384766564416653636508042620171033568502012005283242788074930867385730438731384788187635519773263888375371615865324417) (2818432108419456060283285939118598000683120345844733125419535379514176750510043879439428021935665613167989640709663966849094758196047150974760051445805875200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1329903119933117801040423076603750357723936619894019096773961628549255830154268896917184954888145627696957057473549471666240373326580251821229498067176803627171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((373977453698280467635182158966354698388783901738801080228689534973573414687812733019776644501415444792611545997526247544040789335918184392 : Int) * 24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 + (44503944288944006058497737233918361938734850865493436739009707840537114603081527363255118997650641659870127084450098592737934957617087780664021 : Int) * 4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715) * (1329903119933117801040423076603750357723936619894019096773961628549255830154268896917184954888145627696957057473549471666240373326580251821229498067176803627171840 : Int) = (109055023667385635338016642972044856250030711700951666000176863507915530058224000739998707367485693256588590981872161343189280251365480497095915411135547051895747 : Int) * 4560576539554010619790865397709932838052482436776972148396594096245003417622549687196092348828809219357622064240615465741891786971207789715 * 24180056726056687291644055938250006504071574907163983577708393246350106002804889034857908270693556867217401044973626757568006787756004578567809055766850975039488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) = N3.frac (109055023667385635338016642972044856250030711700951666000176863507915530058224000739998707367485693256588590981872161343189280251365480497095915411135547051895747) (1329903119933117801040423076603750357723936619894019096773961628549255830154268896917184954888145627696957057473549471666240373326580251821229498067176803627171840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1329903119933117801040423076603750357723936619894019096773961628549255830154268896917184954888145627696957057473549471666240373326580251821229498067176803627171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193473947717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (443301039977705933680141025534583452574645539964673032257987209516418610051422965639061651629381875898985685824516490555413457775526750607076499355725601209057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((109055023667385635338016642972044856250030711700951666000176863507915530058224000739998707367485693256588590981872161343189280251365480497095915411135547051895747 : Int) * 1193473947717 + (1 : Int) * 1329903119933117801040423076603750357723936619894019096773961628549255830154268896917184954888145627696957057473549471666240373326580251821229498067176803627171840) * (443301039977705933680141025534583452574645539964673032257987209516418610051422965639061651629381875898985685824516490555413457775526750607076499355725601209057280 : Int) = (36351674556166649330050145247395355420686664039387645730264754477005632612235903603482298954386521094697469825952917105872412850608489632525776107838832036641089 : Int) * 1329903119933117801040423076603750357723936619894019096773961628549255830154268896917184954888145627696957057473549471666240373326580251821229498067176803627171840 * 1193473947717 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogUp - q11EdgeS002G021082F03LogDown) / q11EdgeS002G021082F03LogDown)) = N3.frac (36351674556166649330050145247395355420686664039387645730264754477005632612235903603482298954386521094697469825952917105872412850608489632525776107838832036641089) (443301039977705933680141025534583452574645539964673032257987209516418610051422965639061651629381875898985685824516490555413457775526750607076499355725601209057280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G021082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (443301039977705933680141025534583452574645539964673032257987209516418610051422965639061651629381875898985685824516490555413457775526750607076499355725601209057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8455296325258368180849857817355794002049361037534199376258606138542530251530131638318284065806996839503968922128991900547284274588141452924280154337417625600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((36351674556166649330050145247395355420686664039387645730264754477005632612235903603482298954386521094697469825952917105872412850608489632525776107838832036641089 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 443301039977705933680141025534583452574645539964673032257987209516418610051422965639061651629381875898985685824516490555413457775526750607076499355725601209057280) * (8455296325258368180849857817355794002049361037534199376258606138542530251530131638318284065806996839503968922128991900547284274588141452924280154337417625600000000000000000000 : Int) = (29997177210910014978533224082701181191993217329561287564746698711841086675040061673842092404354220892927526980892084166957643252904091016140186610305438376553431635797505717629 : Int) * 443301039977705933680141025534583452574645539964673032257987209516418610051422965639061651629381875898985685824516490555413457775526750607076499355725601209057280 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogUp - q11EdgeS002G021082F03LogDown) / q11EdgeS002G021082F03LogDown)) + ((q11EdgeS002G021082F03LogK : Rat) * L2.hi)) = N3.frac (29997177210910014978533224082701181191993217329561287564746698711841086675040061673842092404354220892927526980892084166957643252904091016140186610305438376553431635797505717629) (8455296325258368180849857817355794002049361037534199376258606138542530251530131638318284065806996839503968922128991900547284274588141452924280154337417625600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2818432108419456060283285939118598000683120345844733125419535379514176750510043879439428021935665613167989640709663966849094758196047150974760051445805875200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900779331094 : Int) * 2818432108419456060283285939118598000683120345844733125419535379514176750510043879439428021935665613167989640709663966849094758196047150974760051445805875200000000000000000000 ≤ (9999059070300976779440457908222884284092245073642855038502384766564416653636508042620171033568502012005283242788074930867385730438731384788187635519773263888375371615865324417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706300598195339397575197576164865738452514098801002121529718455104260393499018114262715586772083249687679772331510348965815830669848551338827757920760540668990236529988206592 rfl
  have hInt114 : (9999059070300976779440457908222884284092245073642855038502384766564416653636508042620171033568502012005283242788074930867385730438731384788187635519773263888375371615865324417 : Int) * 1099511627776 < ((3900779331094 : Int)+1) * 2818432108419456060283285939118598000683120345844733125419535379514176750510043879439428021935665613167989640709663966849094758196047150974760051445805875200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112131510224116662708088362953732262230606247043731003889816924409916357011025765176712435163582363480309868378153617883278927526198599635932293525045334531009763470011793407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogK : Rat) * L2.lo))) = N3.frac (3900779331094) 1099511627776 := root129_rdn_cert (3900779331094 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8455296325258368180849857817355794002049361037534199376258606138542530251530131638318284065806996839503968922128991900547284274588141452924280154337417625600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900779331096 : Int)-1) * 8455296325258368180849857817355794002049361037534199376258606138542530251530131638318284065806996839503968922128991900547284274588141452924280154337417625600000000000000000000 < (29997177210910014978533224082701181191993217329561287564746698711841086675040061673842092404354220892927526980892084166957643252904091016140186610305438376553431635797505717629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453249760866542657149366469658756812453703160657816937643523137492768661057630570500911107942433098817141881286969598538029008739496384637037431891302482449903510928809263103 rfl
  have hInt118 : (29997177210910014978533224082701181191993217329561287564746698711841086675040061673842092404354220892927526980892084166957643252904091016140186610305438376553431635797505717629 : Int) * 1099511627776 ≤ (3900779331096 : Int) * 8455296325258368180849857817355794002049361037534199376258606138542530251530131638318284065806996839503968922128991900547284274588141452924280154337417625600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7002046564391825523700491347697037189595657876876382438615083001049761590472501067817372957864563740686827040842022302009255265848645068287242722446115143150096489071190736896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogUp - q11EdgeS002G021082F03LogDown) / q11EdgeS002G021082F03LogDown)) + ((q11EdgeS002G021082F03LogK : Rat) * L2.hi))) = N3.frac (3900779331096) 1099511627776 := root129_rup_cert (3900779331096 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G021082F03LogPositive.lo = N3.frac (1950389665547) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G021082F03LogPositive.hi = N3.frac (487597416387) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900779331094 : Int) * 549755813888 = (1950389665547 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogK : Rat) * L2.lo))) = q11EdgeS002G021082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900779331096 : Int) * 137438953472 = (487597416387 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F03LogY * q11EdgeS002G021082F03LogP6) / ((1 : Rat) - (q11EdgeS002G021082F03LogY ^ 2))))) + ((q11EdgeS002G021082F03LogUp - q11EdgeS002G021082F03LogDown) / q11EdgeS002G021082F03LogDown)) + ((q11EdgeS002G021082F03LogK : Rat) * L2.hi))) = q11EdgeS002G021082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G021082F03LogValue : QI := ⟨((1950389665547 : Rat) / 549755813888), ((487597416387 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082F03LogValue_exact : logI q11EdgeS002G021082F03LogArgument = q11EdgeS002G021082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082F03LogArgument q11EdgeS002G021082F03LogK q11EdgeS002G021082F03LogPositive q11EdgeS002G021082F03LogValue q11EdgeS002G021082F03LogK_exact q11EdgeS002G021082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03LogArgument = N3.frac (878966969363898633037055742675856845147519241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (878966969363898633037055742675856845147519241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878966969363898633037055742675856845147519240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F03LogPositive.lo = N3.frac (1950389665547) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G021082F03LogPositive.hi = N3.frac (487597416387) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G021082F03LogValue.lo = N3.frac (1950389665547) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G021082F03LogValue.hi = N3.frac (487597416387) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1950389665547 : Int) * 549755813888 = (1950389665547 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G021082F03LogPositive.lo = q11EdgeS002G021082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487597416387 : Int) * 137438953472 = (487597416387 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G021082F03LogPositive.hi = q11EdgeS002G021082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082F03AtanMagnitude : Rat := ((29633919669244117751421 : Rat) / 893182176650000000000)
def q11EdgeS002G021082F03AtanReduced : Rat := ((893182176650000000000 : Rat) / 29633919669244117751421)
def q11EdgeS002G021082F03AtanRatio : Rat := ((893182176650000000000 : Rat) / 29633919669244117751421)
def q11EdgeS002G021082F03AtanDown : Rat := ((16569934047 : Rat) / 549755813888)
def q11EdgeS002G021082F03AtanUp : Rat := ((33139868095 : Rat) / 1099511627776)
def q11EdgeS002G021082F03AtanIndex : Nat := 0
theorem q11EdgeS002G021082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082F03AtanArgument = q11EdgeS002G021082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082F03AtanArgument = N3.frac (29633919669244117751421) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (29633919669244117751421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29633919669244117751421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082F03AtanMagnitude = N3.frac (29633919669244117751421) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29633919669244117751421 : Int) * 893182176650000000000 = (29633919669244117751421 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082F03AtanArgument = q11EdgeS002G021082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082F03AtanMagnitude = q11EdgeS002G021082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G021082F03AtanMagnitude = N3.frac (29633919669244117751421) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (29633919669244117751421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28740737492594117751420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (29633919669244117751421 : Int) = (893182176650000000000 : Int) * 1 * (29633919669244117751421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082F03AtanMagnitude) = N3.frac (893182176650000000000) (29633919669244117751421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082F03AtanReduced = N3.frac (893182176650000000000) (29633919669244117751421) := rfl
  have hInt14 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 29633919669244117751421 = (893182176650000000000 : Int) * 29633919669244117751421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082F03AtanMagnitude) = q11EdgeS002G021082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082F03AtanIndex_exact : atIdx q11EdgeS002G021082F03AtanReduced = q11EdgeS002G021082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G021082F03AtanReduced = N3.frac (893182176650000000000) (29633919669244117751421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29633919669244117751421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29633919669244117751420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 29633919669244117751421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22488462256044117751420 rfl
  have hBridge13 : q11EdgeS002G021082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082F03AtanIndex]
theorem q11EdgeS002G021082F03AtanRatio_exact : (q11EdgeS002G021082F03AtanReduced - (q11EdgeS002G021082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082F03AtanReduced * ((q11EdgeS002G021082F03AtanIndex : Rat) / 4)) = q11EdgeS002G021082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G021082F03AtanReduced = N3.frac (893182176650000000000) (29633919669244117751421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 29633919669244117751421) * (29633919669244117751421 : Int) = (893182176650000000000 : Int) * 29633919669244117751421 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082F03AtanReduced - ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (29633919669244117751421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29633919669244117751421 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082F03AtanReduced * ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082F03AtanReduced * ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (29633919669244117751421 : Int) = (893182176650000000000 : Int) * 29633919669244117751421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F03AtanReduced - ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F03AtanReduced * ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (29633919669244117751421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082F03AtanRatio = N3.frac (893182176650000000000) (29633919669244117751421) := rfl
  have hInt35 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29633919669244117751421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 29633919669244117751421 = (893182176650000000000 : Int) * 29633919669244117751421 := rfl
  have hBridge38 : ((q11EdgeS002G021082F03AtanReduced - ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F03AtanReduced * ((q11EdgeS002G021082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082F03AtanDown_exact : rdn q11EdgeS002G021082F03AtanRatio = q11EdgeS002G021082F03AtanDown := by
  have hBridge1 : q11EdgeS002G021082F03AtanRatio = N3.frac (893182176650000000000) (29633919669244117751421) := rfl
  have hInt2 : 0 < (29633919669244117751421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33139868094 : Int) * 29633919669244117751421 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010107662904178938426 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((33139868094 : Int)+1) * 29633919669244117751421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27623812006339938812994 rfl
  have hBridge5 : (rdn q11EdgeS002G021082F03AtanRatio) = N3.frac (33139868094) 1099511627776 := root129_rdn_cert (33139868094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33139868094 : Int) * 549755813888 = (16569934047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082F03AtanRatio) = q11EdgeS002G021082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082F03AtanUp_exact : rup q11EdgeS002G021082F03AtanRatio = q11EdgeS002G021082F03AtanUp := by
  have hBridge1 : q11EdgeS002G021082F03AtanRatio = N3.frac (893182176650000000000) (29633919669244117751421) := rfl
  have hInt2 : 0 < (29633919669244117751421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33139868095 : Int)-1) * 29633919669244117751421 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010107662904178938425 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (33139868095 : Int) * 29633919669244117751421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27623812006339938812995 rfl
  have hBridge5 : (rup q11EdgeS002G021082F03AtanRatio) = N3.frac (33139868095) 1099511627776 := root129_rup_cert (33139868095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F03AtanUp = N3.frac (33139868095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33139868095 : Int) * 1099511627776 = (33139868095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082F03AtanRatio) = q11EdgeS002G021082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082F03AtanH0 : Rat := ((970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G021082F03AtanH1 : Rat := ((3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G021082F03AtanH2 : Rat := ((2124359469837993780114594074567178553897187109100573022478585544468923293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G021082F03AtanH3 : Rat := ((1004072950621883351143331408560988079965002960775 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G021082F03AtanH4 : Rat := ((3322074939511332862258103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G021082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F03AtanP1 : Rat := ((274562714321929798209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G021082F03AtanP2 : Rat := ((75384684095825634331109553426887459607681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G021082F03AtanP3 : Rat := ((20697823483651098371739371699677742708240254912687382636443329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G021082F03AtanP4 : Rat := ((5682850596227426335483042303893578362985855613271687235750525723485477314434197761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G021082F03AtanP5 : Rat := ((1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G021082F03AtanP6 : Rat := ((428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G021082F03AtanH6_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 6 0 = q11EdgeS002G021082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082F03AtanH5_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 5 1 = q11EdgeS002G021082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-274562714321929798209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH6)) = q11EdgeS002G021082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F03AtanDown ^ 2) 5 0 q11EdgeS002G021082F03AtanH6 q11EdgeS002G021082F03AtanH5 q11EdgeS002G021082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_db85847410b108d4 : q11EdgeS002G021082F03AtanH4 = N3.frac (3322074939511332862258103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanH4_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 4 2 = q11EdgeS002G021082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH4 = N3.frac (3322074939511332862258103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db85847410b108d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-274562714321929798209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-274562714321929798209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH5) = N3.frac (-274562714321929798209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-274562714321929798209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322074939511332862258103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH5)) = N3.frac (3322074939511332862258103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322074939511332862258103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322074939511332862258103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH5)) = q11EdgeS002G021082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F03AtanDown ^ 2) 4 1 q11EdgeS002G021082F03AtanH5 q11EdgeS002G021082F03AtanH4 q11EdgeS002G021082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed1f6e995f52c2c9 : q11EdgeS002G021082F03AtanH3 = N3.frac (1004072950621883351143331408560988079965002960775) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanH3_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 3 3 = q11EdgeS002G021082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH3 = N3.frac (1004072950621883351143331408560988079965002960775) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ed1f6e995f52c2c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F03AtanH4 = N3.frac (3322074939511332862258103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_db85847410b108d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-274562714321929798209 : Int) * (3322074939511332862258103 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-101346434730343588814559133065213721207237503 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH4) = N3.frac (-101346434730343588814559133065213721207237503) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-101346434730343588814559133065213721207237503 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004072950621883351143331408560988079965002960775 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH4)) = N3.frac (1004072950621883351143331408560988079965002960775) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004072950621883351143331408560988079965002960775 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004072950621883351143331408560988079965002960775 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH4)) = q11EdgeS002G021082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F03AtanDown ^ 2) 3 2 q11EdgeS002G021082F03AtanH4 q11EdgeS002G021082F03AtanH3 q11EdgeS002G021082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a514fba9356bf764 : q11EdgeS002G021082F03AtanH2 = N3.frac (2124359469837993780114594074567178553897187109100573022478585544468923293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanH2_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 2 4 = q11EdgeS002G021082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH2 = N3.frac (2124359469837993780114594074567178553897187109100573022478585544468923293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a514fba9356bf764
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F03AtanH3 = N3.frac (1004072950621883351143331408560988079965002960775) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ed1f6e995f52c2c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-274562714321929798209 : Int) * (1004072950621883351143331408560988079965002960775 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-275680994699973283062146202829057091550890865581207302294383292251975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH3) = N3.frac (-275680994699973283062146202829057091550890865581207302294383292251975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-275680994699973283062146202829057091550890865581207302294383292251975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124359469837993780114594074567178553897187109100573022478585544468923293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH3)) = N3.frac (2124359469837993780114594074567178553897187109100573022478585544468923293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124359469837993780114594074567178553897187109100573022478585544468923293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124359469837993780114594074567178553897187109100573022478585544468923293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH3)) = q11EdgeS002G021082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F03AtanDown ^ 2) 2 3 q11EdgeS002G021082F03AtanH3 q11EdgeS002G021082F03AtanH2 q11EdgeS002G021082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b4d9be43283cbe30 : q11EdgeS002G021082F03AtanH1 = N3.frac (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanH1_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 1 5 = q11EdgeS002G021082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH1 = N3.frac (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b4d9be43283cbe30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F03AtanH2 = N3.frac (2124359469837993780114594074567178553897187109100573022478585544468923293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a514fba9356bf764
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-274562714321929798209 : Int) * (2124359469837993780114594074567178553897187109100573022478585544468923293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-583269902234215328031705739675171306401965860511061304572366994583355533338522073786989782237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH2) = N3.frac (-583269902234215328031705739675171306401965860511061304572366994583355533338522073786989782237) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-583269902234215328031705739675171306401965860511061304572366994583355533338522073786989782237 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH2)) = N3.frac (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH2)) = q11EdgeS002G021082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F03AtanDown ^ 2) 1 4 q11EdgeS002G021082F03AtanH2 q11EdgeS002G021082F03AtanH1 q11EdgeS002G021082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73c4721344e129ba : q11EdgeS002G021082F03AtanH0 = N3.frac (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanH0_exact : hsum (-q11EdgeS002G021082F03AtanDown ^ 2) 0 6 = q11EdgeS002G021082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge8 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (-274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F03AtanH0 = N3.frac (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73c4721344e129ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F03AtanH1 = N3.frac (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b4d9be43283cbe30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-274562714321929798209 : Int) * (3210574443533728532617792995575027470932517700493901645889450942030135067874775885961609356710249 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-293834677916413279732188153648767102210730131445860604240265683703311490037279672863105028078293391060800920217381347 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH1) = N3.frac (-293834677916413279732188153648767102210730131445860604240265683703311490037279672863105028078293391060800920217381347) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-293834677916413279732188153648767102210730131445860604240265683703311490037279672863105028078293391060800920217381347 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH1)) = N3.frac (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F03AtanDown ^ 2)) * q11EdgeS002G021082F03AtanH1)) = q11EdgeS002G021082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F03AtanDown ^ 2) 0 5 q11EdgeS002G021082F03AtanH1 q11EdgeS002G021082F03AtanH0 q11EdgeS002G021082F03AtanH1_exact hBridge33
theorem q11EdgeS002G021082F03AtanP0_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7c4f6d5590ade95 : q11EdgeS002G021082F03AtanP1 = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanP1_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP1 = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e7c4f6d5590ade95
  have hBridge2 : q11EdgeS002G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge10 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (274562714321929798209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03AtanP0 * (q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274562714321929798209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (274562714321929798209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F03AtanP0 * (q11EdgeS002G021082F03AtanDown ^ 2)) = q11EdgeS002G021082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03AtanDown ^ 2) 0 q11EdgeS002G021082F03AtanP0 q11EdgeS002G021082F03AtanP1 q11EdgeS002G021082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da6217e4fd2e5520 : q11EdgeS002G021082F03AtanP2 = N3.frac (75384684095825634331109553426887459607681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanP2_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP2 = N3.frac (75384684095825634331109553426887459607681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da6217e4fd2e5520
  have hBridge2 : q11EdgeS002G021082F03AtanP1 = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e7c4f6d5590ade95
  have hBridge3 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge10 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274562714321929798209 : Int) * (274562714321929798209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (75384684095825634331109553426887459607681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03AtanP1 * (q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (75384684095825634331109553426887459607681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75384684095825634331109553426887459607681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (75384684095825634331109553426887459607681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F03AtanP1 * (q11EdgeS002G021082F03AtanDown ^ 2)) = q11EdgeS002G021082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03AtanDown ^ 2) 1 q11EdgeS002G021082F03AtanP1 q11EdgeS002G021082F03AtanP2 q11EdgeS002G021082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71f592f08b3a1ae1 : q11EdgeS002G021082F03AtanP3 = N3.frac (20697823483651098371739371699677742708240254912687382636443329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanP3_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP3 = N3.frac (20697823483651098371739371699677742708240254912687382636443329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71f592f08b3a1ae1
  have hBridge2 : q11EdgeS002G021082F03AtanP2 = N3.frac (75384684095825634331109553426887459607681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da6217e4fd2e5520
  have hBridge3 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge10 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75384684095825634331109553426887459607681 : Int) * (274562714321929798209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (20697823483651098371739371699677742708240254912687382636443329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03AtanP2 * (q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (20697823483651098371739371699677742708240254912687382636443329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20697823483651098371739371699677742708240254912687382636443329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (20697823483651098371739371699677742708240254912687382636443329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F03AtanP2 * (q11EdgeS002G021082F03AtanDown ^ 2)) = q11EdgeS002G021082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03AtanDown ^ 2) 2 q11EdgeS002G021082F03AtanP2 q11EdgeS002G021082F03AtanP3 q11EdgeS002G021082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc7dd52345d5b044 : q11EdgeS002G021082F03AtanP4 = N3.frac (5682850596227426335483042303893578362985855613271687235750525723485477314434197761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanP4_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP4 = N3.frac (5682850596227426335483042303893578362985855613271687235750525723485477314434197761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bc7dd52345d5b044
  have hBridge2 : q11EdgeS002G021082F03AtanP3 = N3.frac (20697823483651098371739371699677742708240254912687382636443329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_71f592f08b3a1ae1
  have hBridge3 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge10 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20697823483651098371739371699677742708240254912687382636443329 : Int) * (274562714321929798209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5682850596227426335483042303893578362985855613271687235750525723485477314434197761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03AtanP3 * (q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (5682850596227426335483042303893578362985855613271687235750525723485477314434197761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5682850596227426335483042303893578362985855613271687235750525723485477314434197761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5682850596227426335483042303893578362985855613271687235750525723485477314434197761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F03AtanP3 * (q11EdgeS002G021082F03AtanDown ^ 2)) = q11EdgeS002G021082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03AtanDown ^ 2) 3 q11EdgeS002G021082F03AtanP3 q11EdgeS002G021082F03AtanP4 q11EdgeS002G021082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_45ffb692b1bca622 : q11EdgeS002G021082F03AtanP5 = N3.frac (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanP5_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP5 = N3.frac (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_45ffb692b1bca622
  have hBridge2 : q11EdgeS002G021082F03AtanP4 = N3.frac (5682850596227426335483042303893578362985855613271687235750525723485477314434197761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bc7dd52345d5b044
  have hBridge3 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge10 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5682850596227426335483042303893578362985855613271687235750525723485477314434197761 : Int) * (274562714321929798209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03AtanP4 * (q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F03AtanP4 * (q11EdgeS002G021082F03AtanDown ^ 2)) = q11EdgeS002G021082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03AtanDown ^ 2) 4 q11EdgeS002G021082F03AtanP4 q11EdgeS002G021082F03AtanP5 q11EdgeS002G021082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_acf325fd5950dc8f : q11EdgeS002G021082F03AtanP6 = N3.frac (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanP6_exact : (q11EdgeS002G021082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G021082F03AtanP6 = N3.frac (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_acf325fd5950dc8f
  have hBridge2 : q11EdgeS002G021082F03AtanP5 = N3.frac (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_45ffb692b1bca622
  have hBridge3 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16569934047 : Int) * (16569934047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274562714321929798209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F03AtanDown ^ 2) = (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanDown) := pow_two q11EdgeS002G021082F03AtanDown
  have hBridge10 : (q11EdgeS002G021082F03AtanDown ^ 2) = N3.frac (274562714321929798209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1560298884786199281600689292787301787946943798198973919108586383665113947863828155650731882207529610049 : Int) * (274562714321929798209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F03AtanP5 * (q11EdgeS002G021082F03AtanDown ^ 2)) = N3.frac (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F03AtanP5 * (q11EdgeS002G021082F03AtanDown ^ 2)) = q11EdgeS002G021082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F03AtanDown ^ 2) 5 q11EdgeS002G021082F03AtanP5 q11EdgeS002G021082F03AtanP6 q11EdgeS002G021082F03AtanP5_exact hBridge19
def q11EdgeS002G021082F03AtanSeries : QI := ⟨((63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Rat) / (5005 * 2 ^ 507)), ((63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G021082F03AtanShifted : QI := ⟨((63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Rat) / (5005 * 2 ^ 507)), ((63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G021082F03AtanPositive : QI := ⟨((61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G021082F03AtanValue : QI := ⟨((1693978987941 : Rat) / 1099511627776), ((1693978987943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_704a7625f5773e44 : q11EdgeS002G021082F03AtanSeries.lo = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_402f63620e8135f1 : q11EdgeS002G021082F03AtanSeries.hi = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanSeries_exact : atser q11EdgeS002G021082F03AtanRatio = q11EdgeS002G021082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082F03AtanRatio q11EdgeS002G021082F03AtanDown q11EdgeS002G021082F03AtanUp q11EdgeS002G021082F03AtanH0 q11EdgeS002G021082F03AtanP6 q11EdgeS002G021082F03AtanSeries
    q11EdgeS002G021082F03AtanDown_exact q11EdgeS002G021082F03AtanUp_exact q11EdgeS002G021082F03AtanH0_exact q11EdgeS002G021082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03AtanDown = N3.frac (16569934047) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082F03AtanUp = N3.frac (33139868095) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082F03AtanH0 = N3.frac (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73c4721344e129ba
  have hBridge7 : q11EdgeS002G021082F03AtanP6 = N3.frac (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_acf325fd5950dc8f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16569934047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16569934047 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16569934047 : Int) * (970571598001243554510823359913889877054954045492822745294005683796911272959653989792384415492286027998414512760942564893 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (16082307366772002722228192421440098862021527128431910501383153804957956335252281102800220987577824521193323897016458177832027611971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanH0) = N3.frac (16082307366772002722228192421440098862021527128431910501383153804957956335252281102800220987577824521193323897016458177832027611971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16569934047 : Int) * (428399896960378889626084391332192874178088360990323116598129629612020056297302347913872926424120398892647877809467028602241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) = N3.frac (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) / (13 : Rat)) = N3.frac (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16082307366772002722228192421440098862021527128431910501383153804957956335252281102800220987577824521193323897016458177832027611971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanH0) - ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) / (13 : Rat))) = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16082307366772002722228192421440098862021527128431910501383153804957956335252281102800220987577824521193323897016458177832027611971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7098558038375073973235310855230574393014293474147981647250498966227710531287526928951122427186558559638507168497383496160195966399327 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (63187528997675004267445697026917329888472970949915056244572560765050110869828326681826895458315683719248710527929435365785714256151923117839749508875747807 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanH0) + ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) / (13 : Rat))) = N3.frac (63187528997675004267445697026917329888472970949915056244572560765050110869828326681826895458315683719248710527929435365785714256151923117839749508875747807) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33139868095 : Int) * 549755813888 - (16569934047 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G021082F03AtanUp - q11EdgeS002G021082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((63187528997675004267445697026917329888472970949915056244572560765050110869828326681826895458315683719248710527929435365785714256151923117839749508875747807 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanH0) + ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F03AtanUp - q11EdgeS002G021082F03AtanDown)) = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082F03AtanSeries.lo = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_704a7625f5773e44
  have hBridge52 : q11EdgeS002G021082F03AtanSeries.hi = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_402f63620e8135f1
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanH0) - ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) / (13 : Rat))) = q11EdgeS002G021082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanH0) + ((q11EdgeS002G021082F03AtanDown * q11EdgeS002G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F03AtanUp - q11EdgeS002G021082F03AtanDown)) = q11EdgeS002G021082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48dbbaabc0807209 : q11EdgeS002G021082F03AtanShifted.lo = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9ab0618c67dad5b : q11EdgeS002G021082F03AtanShifted.hi = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanShifted_exact : atanS q11EdgeS002G021082F03AtanReduced = q11EdgeS002G021082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082F03AtanReduced q11EdgeS002G021082F03AtanRatio q11EdgeS002G021082F03AtanIndex q11EdgeS002G021082F03AtanSeries q11EdgeS002G021082F03AtanShifted
    q11EdgeS002G021082F03AtanIndex_exact q11EdgeS002G021082F03AtanRatio_exact q11EdgeS002G021082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03AtanSeries.lo = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_704a7625f5773e44
  have hBridge5 : q11EdgeS002G021082F03AtanSeries.hi = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_402f63620e8135f1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082F03AtanSeries.lo) = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082F03AtanSeries.hi) = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082F03AtanShifted.lo = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48dbbaabc0807209
  have hBridge17 : q11EdgeS002G021082F03AtanShifted.hi = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9ab0618c67dad5b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082F03AtanSeries.lo) = q11EdgeS002G021082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082F03AtanSeries.hi) = q11EdgeS002G021082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bc92e0321dd16820 : q11EdgeS002G021082F03AtanPositive.lo = N3.frac (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7e6d039143159f9 : q11EdgeS002G021082F03AtanPositive.hi = N3.frac (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F03AtanPositive_exact : atanP q11EdgeS002G021082F03AtanMagnitude = q11EdgeS002G021082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082F03AtanMagnitude q11EdgeS002G021082F03AtanReduced q11EdgeS002G021082F03AtanShifted q11EdgeS002G021082F03AtanPositive
    q11EdgeS002G021082F03AtanReduced_exact q11EdgeS002G021082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03AtanMagnitude = N3.frac (29633919669244117751421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (29633919669244117751421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28740737492594117751420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082F03AtanShifted.lo = N3.frac (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48dbbaabc0807209
  have hBridge24 : q11EdgeS002G021082F03AtanShifted.hi = N3.frac (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9ab0618c67dad5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (63187528999582273736968590229806110910825851487057601862741283984050364847236161832314313296292018197499781977594344275729884196043490148879158428304212447 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F03AtanShifted.hi) = N3.frac (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (63187528997675004261979807337368522929081781591387513961951554789956165001445442477831558349224287983956346258995785274864063736408937825796398614748266017 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F03AtanShifted.lo) = N3.frac (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082F03AtanPositive.lo = N3.frac (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc92e0321dd16820
  have hBridge46 : q11EdgeS002G021082F03AtanPositive.hi = N3.frac (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7e6d039143159f9
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F03AtanShifted.hi) = q11EdgeS002G021082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F03AtanShifted.lo) = q11EdgeS002G021082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082F03AtanValue_exact : atanI q11EdgeS002G021082F03AtanArgument = q11EdgeS002G021082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082F03AtanArgument q11EdgeS002G021082F03AtanMagnitude q11EdgeS002G021082F03AtanPositive q11EdgeS002G021082F03AtanValue
    q11EdgeS002G021082F03AtanMagnitude_exact q11EdgeS002G021082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03AtanArgument = N3.frac (29633919669244117751421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (29633919669244117751421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29633919669244117751421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F03AtanPositive.lo = N3.frac (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc92e0321dd16820
  have hBridge10 : q11EdgeS002G021082F03AtanPositive.hi = N3.frac (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7e6d039143159f9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1693978987941 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34413003919520046818160952502417822757702434639858833480742565269865358122757189007867842495819528766276092666642689105627690096498899874789015935104691749133473697234944 rfl
  have hInt13 : (61624038805290212857421626052007579859992644709373786878229119665960728695617872150947118957072846404447445974305264923018401332482371162374666854599611953058583359733469 : Int) * 1099511627776 < ((1693978987941 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5585335905968698444085176483476058484593203642478908880985641022422604892392703929609615541512381161800537836429669672207105726284685067183418831948108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G021082F03AtanPositive.lo) = N3.frac (1693978987941) 1099511627776 := root129_rdn_cert (1693978987941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1693978987943 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34413004254041260409631239017729584610025145706265464241735111801297835389160800348513948648007882289171226526440656859920015852936965537608306378329863023354471207927807 rfl
  have hInt17 : (61624038805326591135876866448271665813128522683551114101151827738546394302678563951346294424062576929421229972381453872547124871572183493432014810870282396040845435912483 : Int) * 1099511627776 ≤ (1693978987943 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5585335571447484852614889968164296632270492576072278119993094490990127625989092588963509389324027638905403976631701917914779969846619404364128388722936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G021082F03AtanPositive.hi) = N3.frac (1693978987943) 1099511627776 := root129_rup_cert (1693978987943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082F03AtanValue.lo = N3.frac (1693978987941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082F03AtanValue.hi = N3.frac (1693978987943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693978987941 : Int) * 1099511627776 = (1693978987941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082F03AtanPositive.lo) = q11EdgeS002G021082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693978987943 : Int) * 1099511627776 = (1693978987943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082F03AtanPositive.hi) = q11EdgeS002G021082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082F03 : EV := ⟨⟨((5313244920711 : Rat) / 1099511627776), ((2656622460359 : Rat) / 549755813888)⟩, ⟨((1950389665547 : Rat) / 1099511627776), ((487597416387 : Rat) / 274877906944)⟩, ⟨((1693978987941 : Rat) / 1099511627776), ((1693978987943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082F03AtU_exact : edge q11EdgeS002G021082F03U q11EdgeS002G021082Y = q11EdgeS002G021082F03 := by
  refine q11Edge082_exact q11EdgeS002G021082F03U q11EdgeS002G021082Y q11EdgeS002G021082F03LogArgument q11EdgeS002G021082F03AtanArgument q11EdgeS002G021082F03LogValue q11EdgeS002G021082F03AtanValue q11EdgeS002G021082F03
    q11EdgeS002G021082F03LogArgument_exact q11EdgeS002G021082F03AtanArgument_exact q11EdgeS002G021082F03LogValue_exact q11EdgeS002G021082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F03U = N3.frac (29633919669244117751421) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (29633919669244117751421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29633919669244117751421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082F03LogValue.lo = N3.frac (1950389665547) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G021082F03LogValue.hi = N3.frac (487597416387) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1950389665547 : Int) * (1099511627776 : Int) = (1950389665547 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) = N3.frac (1950389665547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487597416387 : Int) * (274877906944 : Int) = (487597416387 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) = N3.frac (487597416387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082F03AtanValue.lo = N3.frac (1693978987941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082F03AtanValue.hi = N3.frac (1693978987943) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1950389665547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850878037771 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) - (1 : Rat)) = N3.frac (850878037771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29633919669244117751421 : Int) * (850878037771 : Int) * (5531011438012184438586757611520000 : Int) = (25214851419629876251113169226922591 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) - (1 : Rat))) = N3.frac (25214851419629876251113169226922591) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1693978987941 : Int) * (8642205371894038185291808768 : Int) = (2364112249450791377777578125 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.lo) = N3.frac (2364112249450791377777578125) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25214851419629876251113169226922591 : Int) * 8642205371894038185291808768 + (2364112249450791377777578125 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (26727883259278382732890819226922591 : Int) * 5531011438012184438586757611520000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.lo)) = N3.frac (26727883259278382732890819226922591) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487597416387 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212719509443 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) - (1 : Rat)) = N3.frac (212719509443) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29633919669244117751421 : Int) * (212719509443 : Int) * (1382752859503046109646689402880000 : Int) = (6303712854914877542695603336168503 : Int) * 5030425598317546645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) - (1 : Rat))) = N3.frac (6303712854914877542695603336168503) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1693978987943 : Int) * (8642205371894038185291808768 : Int) = (2364112249453582572079609375 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.hi) = N3.frac (2364112249453582572079609375) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6303712854914877542695603336168503 : Int) * 8642205371894038185291808768 + (2364112249453582572079609375 : Int) * 1382752859503046109646689402880000) * (1382752859503046109646689402880000 : Int) = (6681970814827450754228340836168503 : Int) * 1382752859503046109646689402880000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.hi)) = N3.frac (6681970814827450754228340836168503) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5313244920711 : Int) * 5531011438012184438586757611520000 ≤ (26727883259278382732890819226922591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3391854918711067764657813366767616 rfl
  have hInt80 : (26727883259278382732890819226922591 : Int) * 1099511627776 < ((5313244920711 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139156519301116673928944244752383 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.lo))) = N3.frac (5313244920711) 1099511627776 := root129_rdn_cert (5313244920711 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382752859503046109646689402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5313244920718 : Int)-1) * 1382752859503046109646689402880000 < (6681970814827450754228340836168503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188188480362422280693997086179327 rfl
  have hInt84 : (6681970814827450754228340836168503 : Int) * 1099511627776 ≤ (5313244920718 : Int) * 1382752859503046109646689402880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194564379140623828952692316700672 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.hi))) = N3.frac (5313244920718) 1099511627776 := root129_rup_cert (5313244920718 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082F03.g.lo = N3.frac (5313244920711) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5313244920711 : Int) * 1099511627776 = (5313244920711 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.lo))) = q11EdgeS002G021082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082F03.g.hi = N3.frac (2656622460359) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5313244920718 : Int) * 549755813888 = (2656622460359 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F03AtanValue.hi))) = q11EdgeS002G021082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082F03.l.lo = N3.frac (1950389665547) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1950389665547 : Int) * 1099511627776 = (1950389665547 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.lo) = q11EdgeS002G021082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082F03.l.hi = N3.frac (487597416387) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487597416387 : Int) * 274877906944 = (487597416387 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F03LogValue.hi) = q11EdgeS002G021082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082F03.a.lo = N3.frac (1693978987941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693978987941 : Int) * 1099511627776 = (1693978987941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082F03AtanValue.lo = q11EdgeS002G021082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082F03.a.hi = N3.frac (1693978987943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693978987943 : Int) * 1099511627776 = (1693978987943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082F03AtanValue.hi = q11EdgeS002G021082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082F03_exact : edge (q11EdgeS002G021082X + frequencyEdge 3) q11EdgeS002G021082Y = q11EdgeS002G021082F03 := by
  rw [q11EdgeS002G021082F03U_exact]
  exact q11EdgeS002G021082F03AtU_exact

end Li2Lean.P0.Q11Data
end
