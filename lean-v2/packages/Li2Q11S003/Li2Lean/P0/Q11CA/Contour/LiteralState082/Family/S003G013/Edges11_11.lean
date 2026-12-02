/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082F02U : Rat := ((6172223597635887507989 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082F02LogArgument : Rat := ((38205764338997512617224441555682460538824121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082F02AtanArgument : Rat := ((6172223597635887507989 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082F02U_exact : q11EdgeS003G013082X + frequencyEdge 2 = q11EdgeS003G013082F02U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 2 + (5 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (6172223597635887507989 : Int) * 1266692313233418805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G013082X + frequencyEdge 2) = N3.frac (6172223597635887507989) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082F02U = N3.frac (6172223597635887507989) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6172223597635887507989 : Int) * 1266692313233418805000 = (6172223597635887507989 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X + frequencyEdge 2) = q11EdgeS003G013082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082F02LogArgument_exact : q11EdgeS003G013082F02U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082F02LogArgument := by
  have hBridge1 : q11EdgeS003G013082F02U = N3.frac (6172223597635887507989) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6172223597635887507989 : Int) * (6172223597635887507989 : Int) * (1604509416404629581060776268527628025000000 : Int) = (38096344139213298173098816555682460538824121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082F02U * q11EdgeS003G013082F02U) = N3.frac (38096344139213298173098816555682460538824121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02U ^ 2) = (q11EdgeS003G013082F02U * q11EdgeS003G013082F02U) := pow_two q11EdgeS003G013082F02U
  have hBridge8 : (q11EdgeS003G013082F02U ^ 2) = N3.frac (38096344139213298173098816555682460538824121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38096344139213298173098816555682460538824121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (38205764338997512617224441555682460538824121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082F02U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (38205764338997512617224441555682460538824121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082F02LogArgument = N3.frac (38205764338997512617224441555682460538824121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38205764338997512617224441555682460538824121 : Int) * 1604509416404629581060776268527628025000000 = (38205764338997512617224441555682460538824121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082F02U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082F02AtanArgument_exact : q11EdgeS003G013082F02U / q11EdgeS003G013082Y = q11EdgeS003G013082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G013082F02U = N3.frac (6172223597635887507989) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6172223597635887507989 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (6172223597635887507989 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082F02U / q11EdgeS003G013082Y) = N3.frac (6172223597635887507989) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082F02AtanArgument = N3.frac (6172223597635887507989) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6172223597635887507989 : Int) * 330787242475000000000 = (6172223597635887507989 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082F02U / q11EdgeS003G013082Y) = q11EdgeS003G013082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082F02LogK : Int := 5
def q11EdgeS003G013082F02LogDown : Rat := ((818156661105 : Rat) / 1099511627776)
def q11EdgeS003G013082F02LogUp : Rat := ((409078330553 : Rat) / 549755813888)
def q11EdgeS003G013082F02LogY : Rat := ((-281354966671 : Rat) / 1917668288881)
theorem q11EdgeS003G013082F02LogK_exact : logRed q11EdgeS003G013082F02LogArgument = q11EdgeS003G013082F02LogK := by
  have hBridge1 : q11EdgeS003G013082F02LogArgument = N3.frac (38205764338997512617224441555682460538824121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (240753511057927820245741591439662737582281 : Int) * 38205764338997512617224441555682460538824121 + (-5732700483538827569487426592371059758574169 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082F02LogArgument.num = (38205764338997512617224441555682460538824121 : Int) ∧ q11EdgeS003G013082F02LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (240753511057927820245741591439662737582281) (-5732700483538827569487426592371059758574169) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 38205764338997512617224441555682460538824121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38205764338997512617224441555682460538824121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38205764338997512617224441555682460538824121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25672150662474073296972420296442048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38205764338997512617224441555682460538824121 : Int) * 1 * (25672150662474073296972420296442048400000000 : Int) = (38205764338997512617224441555682460538824121 : Int) * 1604509416404629581060776268527628025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082F02LogArgument / pow2z (4 : Int)) = N3.frac (38205764338997512617224441555682460538824121) (25672150662474073296972420296442048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25672150662474073296972420296442048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25672150662474073296972420296442048399999999 rfl
  have hInt41 : (4 : Int) * 25672150662474073296972420296442048400000000 < (38205764338997512617224441555682460538824121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11928690367096244663783643481279188016472362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G013082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38205764338997512617224441555682460538824121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G013082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G013082F02LogDown_exact : rdn (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK) = q11EdgeS003G013082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogArgument = N3.frac (38205764338997512617224441555682460538824121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51344301324948146593944840592884096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38205764338997512617224441555682460538824121 : Int) * 1 * (51344301324948146593944840592884096800000000 : Int) = (38205764338997512617224441555682460538824121 : Int) * 1604509416404629581060776268527628025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK) = N3.frac (38205764338997512617224441555682460538824121) (51344301324948146593944840592884096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51344301324948146593944840592884096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818156661105 : Int) * 51344301324948146593944840592884096800000000 ≤ (38205764338997512617224441555682460538824121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8804519219554760005478669473780361682384896 rfl
  have hInt18 : (38205764338997512617224441555682460538824121 : Int) * 1099511627776 < ((818156661105 : Int)+1) * 51344301324948146593944840592884096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42539782105393386588466171119103735117615103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK)) = N3.frac (818156661105) 1099511627776 := root129_rdn_cert (818156661105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F02LogDown = N3.frac (818156661105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818156661105 : Int) * 1099511627776 = (818156661105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK)) = q11EdgeS003G013082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F02LogUp_exact : rup (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK) = q11EdgeS003G013082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogArgument = N3.frac (38205764338997512617224441555682460538824121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51344301324948146593944840592884096800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38205764338997512617224441555682460538824121 : Int) * 1 * (51344301324948146593944840592884096800000000 : Int) = (38205764338997512617224441555682460538824121 : Int) * 1604509416404629581060776268527628025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK) = N3.frac (38205764338997512617224441555682460538824121) (51344301324948146593944840592884096800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51344301324948146593944840592884096800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818156661106 : Int)-1) * 51344301324948146593944840592884096800000000 < (38205764338997512617224441555682460538824121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8804519219554760005478669473780361682384895 rfl
  have hInt18 : (38205764338997512617224441555682460538824121 : Int) * 1099511627776 ≤ (818156661106 : Int) * 51344301324948146593944840592884096800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42539782105393386588466171119103735117615104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK)) = N3.frac (818156661106) 1099511627776 := root129_rup_cert (818156661106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F02LogUp = N3.frac (409078330553) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818156661106 : Int) * 549755813888 = (409078330553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082F02LogArgument / pow2z q11EdgeS003G013082F02LogK)) = q11EdgeS003G013082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F02LogY_exact : logCoordinate q11EdgeS003G013082F02LogDown = q11EdgeS003G013082F02LogY := by
  have hBridge1 : q11EdgeS003G013082F02LogDown = N3.frac (818156661105) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818156661105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281354966671 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082F02LogDown - (1 : Rat)) = N3.frac (-281354966671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818156661105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917668288881 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082F02LogDown + (1 : Rat)) = N3.frac (1917668288881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281354966671 : Int) * 1099511627776 * (1917668288881 : Int) = (-281354966671 : Int) * 1099511627776 * (1917668288881 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082F02LogDown - (1 : Rat)) / (q11EdgeS003G013082F02LogDown + (1 : Rat))) = N3.frac (-281354966671) (1917668288881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082F02LogDown = ((q11EdgeS003G013082F02LogDown - (1 : Rat)) / (q11EdgeS003G013082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082F02LogDown = N3.frac (-281354966671) (1917668288881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt23 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281354966671 : Int) * 1917668288881 = (-281354966671 : Int) * 1917668288881 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082F02LogDown = q11EdgeS003G013082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082F02LogH0 : Rat := ((2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588 : Rat) / 2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465)
def q11EdgeS003G013082F02LogH1 : Rat := ((214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403 : Rat) / 633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065)
def q11EdgeS003G013082F02LogH2 : Rat := ((35003618319410992406058029944683078511457313812034753174424813128025475007328 : Rat) / 172323362012877400741282177635177178079101735152849057605504196525389920858665)
def q11EdgeS003G013082F02LogH3 : Rat := ((1361651627839864333049368984931726915022955077318959 : Rat) / 9371889974662301553853081189270461285558292147835253)
def q11EdgeS003G013082F02LogH4 : Rat := ((41164413883411562837953940 : Rat) / 364067714951798464354983939)
def q11EdgeS003G013082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F02LogP1 : Rat := ((79160617270439520822241 : Rat) / 3677451666179782468232161)
def q11EdgeS003G013082F02LogP2 : Rat := ((6266403326637007732083424187957323404720262081 : Rat) / 13523650757088458230668226824344099979160594729921)
def q11EdgeS003G013082F02LogP3 : Rat := ((496052355402121180040103877189695402369771768521194942080434133743521 : Rat) / 49732572009488427342361378826890960484589245354357592382540893658121189281)
def q11EdgeS003G013082F02LogP4 : Rat := ((39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561 : Rat) / 182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241)
def q11EdgeS003G013082F02LogP5 : Rat := ((3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201 : Rat) / 672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801)
def q11EdgeS003G013082F02LogP6 : Rat := ((246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441 : Rat) / 2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961)
theorem q11EdgeS003G013082F02LogH6_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 6 0 = q11EdgeS003G013082F02LogH6 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082F02LogH5_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 5 1 = q11EdgeS003G013082F02LogH5 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79160617270439520822241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3677451666179782468232161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH6)) = q11EdgeS003G013082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 5 0 q11EdgeS003G013082F02LogH6 q11EdgeS003G013082F02LogH5 q11EdgeS003G013082F02LogH6_exact hBridge32
theorem q11EdgeS003G013082F02LogH4_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 4 2 = q11EdgeS003G013082F02LogH4 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH4 = N3.frac (41164413883411562837953940) (364067714951798464354983939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40451968327977607150553771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79160617270439520822241 : Int) * (1 : Int) * (40451968327977607150553771 : Int) = (79160617270439520822241 : Int) * 3677451666179782468232161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH5) = N3.frac (79160617270439520822241) (40451968327977607150553771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40451968327977607150553771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364067714951798464354983939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40451968327977607150553771 + (79160617270439520822241 : Int) * 9) * (364067714951798464354983939 : Int) = (41164413883411562837953940 : Int) * 9 * 40451968327977607150553771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH5)) = N3.frac (41164413883411562837953940) (364067714951798464354983939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364067714951798464354983939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364067714951798464354983939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41164413883411562837953940 : Int) * 364067714951798464354983939 = (41164413883411562837953940 : Int) * 364067714951798464354983939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH5)) = q11EdgeS003G013082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 4 1 q11EdgeS003G013082F02LogH5 q11EdgeS003G013082F02LogH4 q11EdgeS003G013082F02LogH5_exact hBridge32
theorem q11EdgeS003G013082F02LogH3_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 3 3 = q11EdgeS003G013082F02LogH3 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH3 = N3.frac (1361651627839864333049368984931726915022955077318959) (9371889974662301553853081189270461285558292147835253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F02LogH4 = N3.frac (41164413883411562837953940) (364067714951798464354983939) := rfl
  have hInt19 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364067714951798464354983939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1338841424951757364836154455610065897936898878262179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79160617270439520822241 : Int) * (41164413883411562837953940 : Int) * (1338841424951757364836154455610065897936898878262179 : Int) = (3258600412586709744744932760237288155150885579540 : Int) * 3677451666179782468232161 * 364067714951798464354983939 := rfl
  have hBridge23 : ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH4) = N3.frac (3258600412586709744744932760237288155150885579540) (1338841424951757364836154455610065897936898878262179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1338841424951757364836154455610065897936898878262179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9371889974662301553853081189270461285558292147835253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1338841424951757364836154455610065897936898878262179 + (3258600412586709744744932760237288155150885579540 : Int) * 7) * (9371889974662301553853081189270461285558292147835253 : Int) = (1361651627839864333049368984931726915022955077318959 : Int) * 7 * 1338841424951757364836154455610065897936898878262179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH4)) = N3.frac (1361651627839864333049368984931726915022955077318959) (9371889974662301553853081189270461285558292147835253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9371889974662301553853081189270461285558292147835253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9371889974662301553853081189270461285558292147835253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1361651627839864333049368984931726915022955077318959 : Int) * 9371889974662301553853081189270461285558292147835253 = (1361651627839864333049368984931726915022955077318959 : Int) * 9371889974662301553853081189270461285558292147835253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH4)) = q11EdgeS003G013082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 3 2 q11EdgeS003G013082F02LogH4 q11EdgeS003G013082F02LogH3 q11EdgeS003G013082F02LogH4_exact hBridge32
theorem q11EdgeS003G013082F02LogH2_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 2 4 = q11EdgeS003G013082F02LogH2 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH2 = N3.frac (35003618319410992406058029944683078511457313812034753174424813128025475007328) (172323362012877400741282177635177178079101735152849057605504196525389920858665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F02LogH3 = N3.frac (1361651627839864333049368984931726915022955077318959) (9371889974662301553853081189270461285558292147835253) := rfl
  have hInt19 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9371889974662301553853081189270461285558292147835253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34464672402575480148256435527035435615820347030569811521100839305077984171733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79160617270439520822241 : Int) * (1361651627839864333049368984931726915022955077318959 : Int) * (34464672402575480148256435527035435615820347030569811521100839305077984171733 : Int) = (107789183367102451560318883529528579127393356292988330664794764589498167119 : Int) * 3677451666179782468232161 * 9371889974662301553853081189270461285558292147835253 := rfl
  have hBridge23 : ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH3) = N3.frac (107789183367102451560318883529528579127393356292988330664794764589498167119) (34464672402575480148256435527035435615820347030569811521100839305077984171733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34464672402575480148256435527035435615820347030569811521100839305077984171733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172323362012877400741282177635177178079101735152849057605504196525389920858665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34464672402575480148256435527035435615820347030569811521100839305077984171733 + (107789183367102451560318883529528579127393356292988330664794764589498167119 : Int) * 5) * (172323362012877400741282177635177178079101735152849057605504196525389920858665 : Int) = (35003618319410992406058029944683078511457313812034753174424813128025475007328 : Int) * 5 * 34464672402575480148256435527035435615820347030569811521100839305077984171733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH3)) = N3.frac (35003618319410992406058029944683078511457313812034753174424813128025475007328) (172323362012877400741282177635177178079101735152849057605504196525389920858665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172323362012877400741282177635177178079101735152849057605504196525389920858665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172323362012877400741282177635177178079101735152849057605504196525389920858665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35003618319410992406058029944683078511457313812034753174424813128025475007328 : Int) * 172323362012877400741282177635177178079101735152849057605504196525389920858665 = (35003618319410992406058029944683078511457313812034753174424813128025475007328 : Int) * 172323362012877400741282177635177178079101735152849057605504196525389920858665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH3)) = q11EdgeS003G013082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 2 3 q11EdgeS003G013082F02LogH3 q11EdgeS003G013082F02LogH2 q11EdgeS003G013082F02LogH3_exact hBridge32
theorem q11EdgeS003G013082F02LogH1_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 1 5 = q11EdgeS003G013082F02LogH1 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH1 = N3.frac (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403) (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F02LogH2 = N3.frac (35003618319410992406058029944683078511457313812034753174424813128025475007328) (172323362012877400741282177635177178079101735152849057605504196525389920858665) := rfl
  have hInt19 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172323362012877400741282177635177178079101735152849057605504196525389920858665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79160617270439520822241 : Int) * (35003618319410992406058029944683078511457313812034753174424813128025475007328 : Int) * (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) = (2770908032863439000791993787814380881761681435030282692885398865255386816623304781330575398060382048 : Int) * 3677451666179782468232161 * 172323362012877400741282177635177178079101735152849057605504196525389920858665 := rfl
  have hBridge23 : ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH2) = N3.frac (2770908032863439000791993787814380881761681435030282692885398865255386816623304781330575398060382048) (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 + (2770908032863439000791993787814380881761681435030282692885398865255386816623304781330575398060382048 : Int) * 3) * (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) = (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403 : Int) * 3 * 633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH2)) = N3.frac (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403) (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403 : Int) * 633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 = (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403 : Int) * 633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH2)) = q11EdgeS003G013082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 1 4 q11EdgeS003G013082F02LogH2 q11EdgeS003G013082F02LogH1 q11EdgeS003G013082F02LogH2_exact hBridge32
theorem q11EdgeS003G013082F02LogH0_exact : hsum (q11EdgeS003G013082F02LogY ^ 2) 0 6 = q11EdgeS003G013082F02LogH0 := by
  have hBridge1 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt2 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge6 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge8 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F02LogH0 = N3.frac (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588) (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F02LogH1 = N3.frac (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403) (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065) := rfl
  have hInt19 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79160617270439520822241 : Int) * (214007852951516049056297690472999255330206589453574385875143824540221680369872917844569416165289890403 : Int) * (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) = (16940993740363462733103407511306750973205453242678533495898585633608821990841833754764694134863587064021698589604051334853123 : Int) * 3677451666179782468232161 * 633710834755957830166517090055554623345334724055632309546775277024898880659748839189716522301688525065 := rfl
  have hBridge23 : ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH1) = N3.frac (16940993740363462733103407511306750973205453242678533495898585633608821990841833754764694134863587064021698589604051334853123) (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 + (16940993740363462733103407511306750973205453242678533495898585633608821990841833754764694134863587064021698589604051334853123 : Int) * 1) * (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) = (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588 : Int) * 1 * 2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH1)) = N3.frac (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588) (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588 : Int) * 2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 = (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588 : Int) * 2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F02LogY ^ 2) * q11EdgeS003G013082F02LogH1)) = q11EdgeS003G013082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 0 5 q11EdgeS003G013082F02LogH1 q11EdgeS003G013082F02LogH0 q11EdgeS003G013082F02LogH1_exact hBridge32
theorem q11EdgeS003G013082F02LogP0_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F02LogP0 := by
  have hBridge1 : q11EdgeS003G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082F02LogP1_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F02LogP1 := by
  have hBridge1 : q11EdgeS003G013082F02LogP1 = N3.frac (79160617270439520822241) (3677451666179782468232161) := rfl
  have hBridge2 : q11EdgeS003G013082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt4 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge8 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge10 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79160617270439520822241 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1 * 3677451666179782468232161 := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogP0 * (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79160617270439520822241 : Int) * 3677451666179782468232161 = (79160617270439520822241 : Int) * 3677451666179782468232161 := rfl
  have hBridge19 : (q11EdgeS003G013082F02LogP0 * (q11EdgeS003G013082F02LogY ^ 2)) = q11EdgeS003G013082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 0 q11EdgeS003G013082F02LogP0 q11EdgeS003G013082F02LogP1 q11EdgeS003G013082F02LogP0_exact hBridge19
theorem q11EdgeS003G013082F02LogP2_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F02LogP2 := by
  have hBridge1 : q11EdgeS003G013082F02LogP2 = N3.frac (6266403326637007732083424187957323404720262081) (13523650757088458230668226824344099979160594729921) := rfl
  have hBridge2 : q11EdgeS003G013082F02LogP1 = N3.frac (79160617270439520822241) (3677451666179782468232161) := rfl
  have hBridge3 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt4 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge8 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge10 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge9.trans hBridge8
  have hInt11 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13523650757088458230668226824344099979160594729921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79160617270439520822241 : Int) * (79160617270439520822241 : Int) * (13523650757088458230668226824344099979160594729921 : Int) = (6266403326637007732083424187957323404720262081 : Int) * 3677451666179782468232161 * 3677451666179782468232161 := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogP1 * (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (6266403326637007732083424187957323404720262081) (13523650757088458230668226824344099979160594729921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13523650757088458230668226824344099979160594729921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13523650757088458230668226824344099979160594729921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6266403326637007732083424187957323404720262081 : Int) * 13523650757088458230668226824344099979160594729921 = (6266403326637007732083424187957323404720262081 : Int) * 13523650757088458230668226824344099979160594729921 := rfl
  have hBridge19 : (q11EdgeS003G013082F02LogP1 * (q11EdgeS003G013082F02LogY ^ 2)) = q11EdgeS003G013082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 1 q11EdgeS003G013082F02LogP1 q11EdgeS003G013082F02LogP2 q11EdgeS003G013082F02LogP1_exact hBridge19
theorem q11EdgeS003G013082F02LogP3_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F02LogP3 := by
  have hBridge1 : q11EdgeS003G013082F02LogP3 = N3.frac (496052355402121180040103877189695402369771768521194942080434133743521) (49732572009488427342361378826890960484589245354357592382540893658121189281) := rfl
  have hBridge2 : q11EdgeS003G013082F02LogP2 = N3.frac (6266403326637007732083424187957323404720262081) (13523650757088458230668226824344099979160594729921) := rfl
  have hBridge3 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt4 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge8 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge10 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge9.trans hBridge8
  have hInt11 : (13523650757088458230668226824344099979160594729921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49732572009488427342361378826890960484589245354357592382540893658121189281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6266403326637007732083424187957323404720262081 : Int) * (79160617270439520822241 : Int) * (49732572009488427342361378826890960484589245354357592382540893658121189281 : Int) = (496052355402121180040103877189695402369771768521194942080434133743521 : Int) * 13523650757088458230668226824344099979160594729921 * 3677451666179782468232161 := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogP2 * (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (496052355402121180040103877189695402369771768521194942080434133743521) (49732572009488427342361378826890960484589245354357592382540893658121189281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49732572009488427342361378826890960484589245354357592382540893658121189281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49732572009488427342361378826890960484589245354357592382540893658121189281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (496052355402121180040103877189695402369771768521194942080434133743521 : Int) * 49732572009488427342361378826890960484589245354357592382540893658121189281 = (496052355402121180040103877189695402369771768521194942080434133743521 : Int) * 49732572009488427342361378826890960484589245354357592382540893658121189281 := rfl
  have hBridge19 : (q11EdgeS003G013082F02LogP2 * (q11EdgeS003G013082F02LogY ^ 2)) = q11EdgeS003G013082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 2 q11EdgeS003G013082F02LogP2 q11EdgeS003G013082F02LogP3 q11EdgeS003G013082F02LogP2_exact hBridge19
theorem q11EdgeS003G013082F02LogP4_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F02LogP4 := by
  have hBridge1 : q11EdgeS003G013082F02LogP4 = N3.frac (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561) (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241) := rfl
  have hBridge2 : q11EdgeS003G013082F02LogP3 = N3.frac (496052355402121180040103877189695402369771768521194942080434133743521) (49732572009488427342361378826890960484589245354357592382540893658121189281) := rfl
  have hBridge3 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt4 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge8 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge10 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge9.trans hBridge8
  have hInt11 : (49732572009488427342361378826890960484589245354357592382540893658121189281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (496052355402121180040103877189695402369771768521194942080434133743521 : Int) * (79160617270439520822241 : Int) * (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 : Int) = (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561 : Int) * 49732572009488427342361378826890960484589245354357592382540893658121189281 * 3677451666179782468232161 := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogP3 * (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561) (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561 : Int) * 182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 = (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561 : Int) * 182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 := rfl
  have hBridge19 : (q11EdgeS003G013082F02LogP3 * (q11EdgeS003G013082F02LogY ^ 2)) = q11EdgeS003G013082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 3 q11EdgeS003G013082F02LogP3 q11EdgeS003G013082F02LogP4 q11EdgeS003G013082F02LogP3_exact hBridge19
theorem q11EdgeS003G013082F02LogP5_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F02LogP5 := by
  have hBridge1 : q11EdgeS003G013082F02LogP5 = N3.frac (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201) (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801) := rfl
  have hBridge2 : q11EdgeS003G013082F02LogP4 = N3.frac (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561) (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241) := rfl
  have hBridge3 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt4 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge8 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge10 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge9.trans hBridge8
  have hInt11 : (182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39267810652087357018436351332503308588329620992739246120713008338293901004828864913326450561 : Int) * (79160617270439520822241 : Int) * (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 : Int) = (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201 : Int) * 182889129799699229485286317476350540648004249366704851240050584999970816929220444210596398932666241 * 3677451666179782468232161 := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogP4 * (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201) (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201 : Int) * 672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 = (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201 : Int) * 672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 := rfl
  have hBridge19 : (q11EdgeS003G013082F02LogP4 * (q11EdgeS003G013082F02LogY ^ 2)) = q11EdgeS003G013082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 4 q11EdgeS003G013082F02LogP4 q11EdgeS003G013082F02LogP5 q11EdgeS003G013082F02LogP4_exact hBridge19
theorem q11EdgeS003G013082F02LogP6_exact : (q11EdgeS003G013082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F02LogP6 := by
  have hBridge1 : q11EdgeS003G013082F02LogP6 = N3.frac (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441) (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961) := rfl
  have hBridge2 : q11EdgeS003G013082F02LogP5 = N3.frac (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201) (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801) := rfl
  have hBridge3 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hInt4 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge8 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge10 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge9.trans hBridge8
  have hInt11 : (672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3108464130077975415967697675227252589503250926189984503065559320723888433184557821709124714245093745219024755727201 : Int) * (79160617270439520822241 : Int) * (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 : Int) = (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441 : Int) * 672565935108074436937804487088401327965067334991127741216021139453150010252622643903207439713876169687811079199869515176801 * 3677451666179782468232161 := rfl
  have hBridge15 : (q11EdgeS003G013082F02LogP5 * (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441) (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441 : Int) * 2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 = (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441 : Int) * 2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 := rfl
  have hBridge19 : (q11EdgeS003G013082F02LogP5 * (q11EdgeS003G013082F02LogY ^ 2)) = q11EdgeS003G013082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02LogY ^ 2) 5 q11EdgeS003G013082F02LogP5 q11EdgeS003G013082F02LogP6 q11EdgeS003G013082F02LogP5_exact hBridge19
def q11EdgeS003G013082F02LogPositive : QI := ⟨((3485636965943 : Rat) / 1099511627776), ((3485636966011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082F02LogPositive_exact : logPos q11EdgeS003G013082F02LogArgument q11EdgeS003G013082F02LogK = q11EdgeS003G013082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082F02LogArgument q11EdgeS003G013082F02LogK q11EdgeS003G013082F02LogDown q11EdgeS003G013082F02LogUp q11EdgeS003G013082F02LogY q11EdgeS003G013082F02LogH0 q11EdgeS003G013082F02LogP6 q11EdgeS003G013082F02LogPositive
    q11EdgeS003G013082F02LogDown_exact q11EdgeS003G013082F02LogUp_exact q11EdgeS003G013082F02LogY_exact q11EdgeS003G013082F02LogH0_exact q11EdgeS003G013082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02LogDown = N3.frac (818156661105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082F02LogUp = N3.frac (409078330553) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082F02LogY = N3.frac (-281354966671) (1917668288881) := rfl
  have hBridge7 : q11EdgeS003G013082F02LogH0 = N3.frac (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588) (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465) := rfl
  have hBridge8 : q11EdgeS003G013082F02LogP6 = N3.frac (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441) (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818156661105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818156661104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917668288881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917668288880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281354966671 : Int) * 1 < (0 : Int) * 1917668288881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281354966670 rfl
  have hBridge16 : q11EdgeS003G013082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082F02LogY) = N3.frac (281354966671) (1917668288881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281354966671) (1917668288881))
  have hInt18 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281354966671 : Int) * (2347381958889841386722595955272617352372163768986936156809411833838773607516179294879378472743444515032287088017151921422468588 : Int) * (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) = (-660447572807558015521812406918326661895606400011473165833516896208821138330229060604047811163926713460646892137969422328162260487284430548 : Int) * 1917668288881 * 2330440965149477923989492547761310601398958315744257623313513248205164785525337461124613778608580927968265389427547870087615465 := rfl
  have hBridge22 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0) = N3.frac (-660447572807558015521812406918326661895606400011473165833516896208821138330229060604047811163926713460646892137969422328162260487284430548) (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-660447572807558015521812406918326661895606400011473165833516896208821138330229060604047811163926713460646892137969422328162260487284430548 : Int) * (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) = (-1320895145615116031043624813836653323791212800022946331667033792417642276660458121208095622327853426921293784275938844656324520974568861096 : Int) * 1 * 4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) = N3.frac (-1320895145615116031043624813836653323791212800022946331667033792417642276660458121208095622327853426921293784275938844656324520974568861096) (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4743024051789301705815815906784382794151308626576394908363404895966858242581816706577185829484578087413854373096287784721438095086585340137645468627372083390641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281354966671 : Int) * (246067939299992341870246488886004008994194852223568247847225449896471334023275873873984944814955585314891528779274990812634623557409477441 : Int) * (4743024051789301705815815906784382794151308626576394908363404895966858242581816706577185829484578087413854373096287784721438095086585340137645468627372083390641 : Int) = (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * 1917668288881 * 2473328718678951792031542098486531475345893813308270371126259506151161643270936385665199503843251395795073967141092766336727036675035646637829296961 := rfl
  have hBridge32 : ((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) = N3.frac (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911) (4743024051789301705815815906784382794151308626576394908363404895966858242581816706577185829484578087413854373096287784721438095086585340137645468627372083390641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917668288881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281354966671 : Int) * (-281354966671 : Int) * (3677451666179782468232161 : Int) = (79160617270439520822241 : Int) * 1917668288881 * 1917668288881 := rfl
  have hBridge37 : (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) = N3.frac (79160617270439520822241) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082F02LogY ^ 2) = (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogY) := pow_two q11EdgeS003G013082F02LogY
  have hBridge39 : (q11EdgeS003G013082F02LogY ^ 2) = N3.frac (79160617270439520822241) (3677451666179782468232161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3677451666179782468232161 - (79160617270439520822241 : Int) * 1) * (3677451666179782468232161 : Int) = (3598291048909342947409920 : Int) * 1 * 3677451666179782468232161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2)) = N3.frac (3598291048909342947409920) (3677451666179782468232161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4743024051789301705815815906784382794151308626576394908363404895966858242581816706577185829484578087413854373096287784721438095086585340137645468627372083390641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3677451666179782468232161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4640925983411908438912394013440123674740816261101964534167144602023806423993044947565785941706983576837823579943925767021799564999972268537728477023595680235520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3598291048909342947409920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * 3677451666179782468232161 * (4640925983411908438912394013440123674740816261101964534167144602023806423993044947565785941706983576837823579943925767021799564999972268537728477023595680235520 : Int) = (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * 4743024051789301705815815906784382794151308626576394908363404895966858242581816706577185829484578087413854373096287784721438095086585340137645468627372083390641 * (3598291048909342947409920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))) = N3.frac (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911) (4640925983411908438912394013440123674740816261101964534167144602023806423993044947565785941706983576837823579943925767021799564999972268537728477023595680235520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4640925983411908438912394013440123674740816261101964534167144602023806423993044947565785941706983576837823579943925767021799564999972268537728477023595680235520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * (2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 : Int) = (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * 1 * 4640925983411908438912394013440123674740816261101964534167144602023806423993044947565785941706983576837823579943925767021799564999972268537728477023595680235520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2)))) = N3.frac (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911) (2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G013082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G013082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409078330553 : Int) * 1099511627776 - (818156661105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G013082F02LogUp - q11EdgeS003G013082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818156661105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818156661105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818156661105 : Int) = (1 : Int) * 1099511627776 * (818156661105 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082F02LogUp - q11EdgeS003G013082F02LogDown) / q11EdgeS003G013082F02LogDown) = N3.frac (1) (818156661105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2187865106465613978344414320621772589520670523090926137535939598096937314168149760995299086804720829080688259116422147310276937785701212310643424882552249253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1320895145615116031043624813836653323791212800022946331667033792417642276660458121208095622327853426921293784275938844656324520974568861096 : Int) * 2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 - (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * 4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665) * (2187865106465613978344414320621772589520670523090926137535939598096937314168149760995299086804720829080688259116422147310276937785701212310643424882552249253888 : Int) = (-646661929182919175559495067725004735591939794848824860321729526950955913198298360404285128667284635361694272930062458469590659111859019952502164770655004263813 : Int) * 4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 * 2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) = N3.frac (-646661929182919175559495067725004735591939794848824860321729526950955913198298360404285128667284635361694272930062458469590659111859019952502164770655004263813) (2187865106465613978344414320621772589520670523090926137535939598096937314168149760995299086804720829080688259116422147310276937785701212310643424882552249253888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2187865106465613978344414320621772589520670523090926137535939598096937314168149760995299086804720829080688259116422147310276937785701212310643424882552249253888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (208651075979768178781930381834199198677126934346287359002679786500638705651106811618356617622825701625889612113611426096942609575815316420616476524596428800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-646661929182919175559495067725004735591939794848824860321729526950955913198298360404285128667284635361694272930062458469590659111859019952502164770655004263813 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2187865106465613978344414320621772589520670523090926137535939598096937314168149760995299086804720829080688259116422147310276937785701212310643424882552249253888) * (208651075979768178781930381834199198677126934346287359002679786500638705651106811618356617622825701625889612113611426096942609575815316420616476524596428800000000000000000000 : Int) = (661459037854929478144006113014478675872500735419271732104512526983589496386995110184023897852286277454151702487724099308971873724206452311314137055562574381086486496437846923 : Int) * 2187865106465613978344414320621772589520670523090926137535939598096937314168149760995299086804720829080688259116422147310276937785701212310643424882552249253888 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogK : Rat) * L2.lo)) = N3.frac (661459037854929478144006113014478675872500735419271732104512526983589496386995110184023897852286277454151702487724099308971873724206452311314137055562574381086486496437846923) (208651075979768178781930381834199198677126934346287359002679786500638705651106811618356617622825701625889612113611426096942609575815316420616476524596428800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1320895145615116031043624813836653323791212800022946331667033792417642276660458121208095622327853426921293784275938844656324520974568861096 : Int) * 2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 + (69232436860550996417458438687076429868934076879841814613749983955444672584625691832053433802367602968616603119673152355632645716695574980512081368911 : Int) * 4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665) * (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 : Int) = (-22633167516832830311785961606822908792370848448359221037190973678775958020881094223564683842439435606703037756623490240537245013443311081035667818259127778885329 : Int) * 4469012737976385484887414355088933668198705438169136238501264804090122598685011245744926962736313149200514605213220832154633632316063144665 * 2320462991705954219456197006720061837370408130550982267083572301011903211996522473782892970853491788418911789971962883510899782499986134268864238511797840117760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) = N3.frac (-22633167516832830311785961606822908792370848448359221037190973678775958020881094223564683842439435606703037756623490240537245013443311081035667818259127778885329) (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818156661105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22633167516832830311785961606822908792370848448359221037190973678775958020881094223564683842439435606703037756623490240537245013443311081035667818259127778885329 : Int) * 818156661105 + (1 : Int) * 76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080) * (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 : Int) = (-22633167516739235426641502670123148411310665158325597240959787196741702107978619015163092225069876174350800892514112515459247861962966423770739245590506530881233 : Int) * 76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 * 818156661105 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogUp - q11EdgeS003G013082F02LogDown) / q11EdgeS003G013082F02LogDown)) = N3.frac (-22633167516739235426641502670123148411310665158325597240959787196741702107978619015163092225069876174350800892514112515459247861962966423770739245590506530881233) (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1460557531858377251473512672839394390739888540424011513018758505504470939557747681328496323359779911381227284795279982678598267030707214944315335672175001600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22633167516739235426641502670123148411310665158325597240959787196741702107978619015163092225069876174350800892514112515459247861962966423770739245590506530881233 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080) * (1460557531858377251473512672839394390739888540424011513018758505504470939557747681328496323359779911381227284795279982678598267030707214944315335672175001600000000000000000000 : Int) = (4630213265073444787680415629958686771234639474249677268802534641477645604043045762221659016767313761810308026427223672504751542359909055307810237646211052484213540686140647219 : Int) * 76575278726296489242054501221762040633223468308182414813757885933392805995885241634835468038165229017824089069074775155859692822499542430872519870889328723886080 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogUp - q11EdgeS003G013082F02LogDown) / q11EdgeS003G013082F02LogDown)) + ((q11EdgeS003G013082F02LogK : Rat) * L2.hi)) = N3.frac (4630213265073444787680415629958686771234639474249677268802534641477645604043045762221659016767313761810308026427223672504751542359909055307810237646211052484213540686140647219) (1460557531858377251473512672839394390739888540424011513018758505504470939557747681328496323359779911381227284795279982678598267030707214944315335672175001600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (208651075979768178781930381834199198677126934346287359002679786500638705651106811618356617622825701625889612113611426096942609575815316420616476524596428800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3485636965943 : Int) * 208651075979768178781930381834199198677126934346287359002679786500638705651106811618356617622825701625889612113611426096942609575815316420616476524596428800000000000000000000 ≤ (661459037854929478144006113014478675872500735419271732104512526983589496386995110184023897852286277454151702487724099308971873724206452311314137055562574381086486496437846923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158793117855771089034489012591793929522531866180389274248303214486469266559568542649651569175837985589522415786733409061241915829002288812984618208454156735020295920442933248 rfl
  have hInt115 : (661459037854929478144006113014478675872500735419271732104512526983589496386995110184023897852286277454151702487724099308971873724206452311314137055562574381086486496437846923 : Int) * 1099511627776 < ((3485636965943 : Int)+1) * 208651075979768178781930381834199198677126934346287359002679786500638705651106811618356617622825701625889612113611426096942609575815316420616476524596428800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49857958123997089747441369242405269154595068165898084754376572014169439091538268968705048446987716036367196326878017035700693746813027607631858316142272064979704079557066751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogK : Rat) * L2.lo))) = N3.frac (3485636965943) 1099511627776 := root129_rdn_cert (3485636965943 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1460557531858377251473512672839394390739888540424011513018758505504470939557747681328496323359779911381227284795279982678598267030707214944315335672175001600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3485636966011 : Int)-1) * 1460557531858377251473512672839394390739888540424011513018758505504470939557747681328496323359779911381227284795279982678598267030707214944315335672175001600000000000000000000 < (4630213265073444787680415629958686771234639474249677268802534641477645604043045762221659016767313761810308026427223672504751542359909055307810237646211052484213540686140647219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043046866018985738915767327118650439648760871725752622228713767138293658222700937833691710769981228904802963825486982032113641692609391428112560968903046998906947040857554943 rfl
  have hInt119 : (4630213265073444787680415629958686771234639474249677268802534641477645604043045762221659016767313761810308026427223672504751542359909055307810237646211052484213540686140647219 : Int) * 1099511627776 ≤ (3485636966011 : Int) * 1460557531858377251473512672839394390739888540424011513018758505504470939557747681328496323359779911381227284795279982678598267030707214944315335672175001600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417510665839391512557745345720743951091127668698258890790044738366177281335046743494804612589798682476424320969793000646484625338097823516202774703271954601093052959142445056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogUp - q11EdgeS003G013082F02LogDown) / q11EdgeS003G013082F02LogDown)) + ((q11EdgeS003G013082F02LogK : Rat) * L2.hi))) = N3.frac (3485636966011) 1099511627776 := root129_rup_cert (3485636966011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082F02LogPositive.lo = N3.frac (3485636965943) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G013082F02LogPositive.hi = N3.frac (3485636966011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3485636965943 : Int) * 1099511627776 = (3485636965943 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogK : Rat) * L2.lo))) = q11EdgeS003G013082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3485636966011 : Int) * 1099511627776 = (3485636966011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082F02LogY * q11EdgeS003G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F02LogY) * q11EdgeS003G013082F02LogP6) / ((1 : Rat) - (q11EdgeS003G013082F02LogY ^ 2))))) + ((q11EdgeS003G013082F02LogUp - q11EdgeS003G013082F02LogDown) / q11EdgeS003G013082F02LogDown)) + ((q11EdgeS003G013082F02LogK : Rat) * L2.hi))) = q11EdgeS003G013082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082F02LogValue : QI := ⟨((3485636965943 : Rat) / 1099511627776), ((3485636966011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082F02LogValue_exact : logI q11EdgeS003G013082F02LogArgument = q11EdgeS003G013082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082F02LogArgument q11EdgeS003G013082F02LogK q11EdgeS003G013082F02LogPositive q11EdgeS003G013082F02LogValue q11EdgeS003G013082F02LogK_exact q11EdgeS003G013082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02LogArgument = N3.frac (38205764338997512617224441555682460538824121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (38205764338997512617224441555682460538824121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38205764338997512617224441555682460538824120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F02LogPositive.lo = N3.frac (3485636965943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082F02LogPositive.hi = N3.frac (3485636966011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082F02LogValue.lo = N3.frac (3485636965943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082F02LogValue.hi = N3.frac (3485636966011) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3485636965943 : Int) * 1099511627776 = (3485636965943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082F02LogPositive.lo = q11EdgeS003G013082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3485636966011 : Int) * 1099511627776 = (3485636966011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082F02LogPositive.hi = q11EdgeS003G013082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082F02AtanMagnitude : Rat := ((6172223597635887507989 : Rat) / 330787242475000000000)
def q11EdgeS003G013082F02AtanReduced : Rat := ((330787242475000000000 : Rat) / 6172223597635887507989)
def q11EdgeS003G013082F02AtanRatio : Rat := ((330787242475000000000 : Rat) / 6172223597635887507989)
def q11EdgeS003G013082F02AtanDown : Rat := ((7365749427 : Rat) / 137438953472)
def q11EdgeS003G013082F02AtanUp : Rat := ((58925995417 : Rat) / 1099511627776)
def q11EdgeS003G013082F02AtanIndex : Nat := 0
theorem q11EdgeS003G013082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082F02AtanArgument = q11EdgeS003G013082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082F02AtanArgument = N3.frac (6172223597635887507989) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (6172223597635887507989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6172223597635887507989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082F02AtanMagnitude = N3.frac (6172223597635887507989) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6172223597635887507989 : Int) * 330787242475000000000 = (6172223597635887507989 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082F02AtanArgument = q11EdgeS003G013082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082F02AtanMagnitude = q11EdgeS003G013082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G013082F02AtanMagnitude = N3.frac (6172223597635887507989) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (6172223597635887507989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5841436355160887507988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (6172223597635887507989 : Int) = (330787242475000000000 : Int) * 1 * (6172223597635887507989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082F02AtanMagnitude) = N3.frac (330787242475000000000) (6172223597635887507989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082F02AtanReduced = N3.frac (330787242475000000000) (6172223597635887507989) := rfl
  have hInt14 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 6172223597635887507989 = (330787242475000000000 : Int) * 6172223597635887507989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082F02AtanMagnitude) = q11EdgeS003G013082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082F02AtanIndex_exact : atIdx q11EdgeS003G013082F02AtanReduced = q11EdgeS003G013082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G013082F02AtanReduced = N3.frac (330787242475000000000) (6172223597635887507989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6172223597635887507989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6172223597635887507988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 6172223597635887507989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3525925657835887507988 rfl
  have hBridge13 : q11EdgeS003G013082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082F02AtanIndex]
theorem q11EdgeS003G013082F02AtanRatio_exact : (q11EdgeS003G013082F02AtanReduced - (q11EdgeS003G013082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082F02AtanReduced * ((q11EdgeS003G013082F02AtanIndex : Rat) / 4)) = q11EdgeS003G013082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G013082F02AtanReduced = N3.frac (330787242475000000000) (6172223597635887507989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 6172223597635887507989) * (6172223597635887507989 : Int) = (330787242475000000000 : Int) * 6172223597635887507989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082F02AtanReduced - ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (6172223597635887507989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6172223597635887507989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082F02AtanReduced * ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082F02AtanReduced * ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (6172223597635887507989 : Int) = (330787242475000000000 : Int) * 6172223597635887507989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F02AtanReduced - ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F02AtanReduced * ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (6172223597635887507989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082F02AtanRatio = N3.frac (330787242475000000000) (6172223597635887507989) := rfl
  have hInt35 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6172223597635887507989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 6172223597635887507989 = (330787242475000000000 : Int) * 6172223597635887507989 := rfl
  have hBridge38 : ((q11EdgeS003G013082F02AtanReduced - ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F02AtanReduced * ((q11EdgeS003G013082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082F02AtanDown_exact : rdn q11EdgeS003G013082F02AtanRatio = q11EdgeS003G013082F02AtanDown := by
  have hBridge1 : q11EdgeS003G013082F02AtanRatio = N3.frac (330787242475000000000) (6172223597635887507989) := rfl
  have hInt2 : 0 < (6172223597635887507989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58925995416 : Int) * 6172223597635887507989 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402321252748522621576 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((58925995416 : Int)+1) * 6172223597635887507989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5769902344887364886412 rfl
  have hBridge5 : (rdn q11EdgeS003G013082F02AtanRatio) = N3.frac (58925995416) 1099511627776 := root129_rdn_cert (58925995416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58925995416 : Int) * 137438953472 = (7365749427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082F02AtanRatio) = q11EdgeS003G013082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082F02AtanUp_exact : rup q11EdgeS003G013082F02AtanRatio = q11EdgeS003G013082F02AtanUp := by
  have hBridge1 : q11EdgeS003G013082F02AtanRatio = N3.frac (330787242475000000000) (6172223597635887507989) := rfl
  have hInt2 : 0 < (6172223597635887507989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58925995417 : Int)-1) * 6172223597635887507989 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402321252748522621575 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (58925995417 : Int) * 6172223597635887507989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5769902344887364886413 rfl
  have hBridge5 : (rup q11EdgeS003G013082F02AtanRatio) = N3.frac (58925995417) 1099511627776 := root129_rup_cert (58925995417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F02AtanUp = N3.frac (58925995417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58925995417 : Int) * 1099511627776 = (58925995417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082F02AtanRatio) = q11EdgeS003G013082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082F02AtanH0 : Rat := ((925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G013082F02AtanH1 : Rat := ((48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G013082F02AtanH2 : Rat := ((517916624999412956085374413085606827077211850875210530776307064750133 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G013082F02AtanH3 : Rat := ((3916183734683931662195394680732824585699195895 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G013082F02AtanH4 : Rat := ((207295836864672231947663 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G013082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F02AtanP1 : Rat := ((54254264621350828329 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G013082F02AtanP2 : Rat := ((2943525229603560139637341577134428932241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G013082F02AtanP3 : Rat := ((159698796726534006777243199235056765391029988856328364255289 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G013082F02AtanP4 : Rat := ((8664340777312691437846840527730729436295504598380200307353881305937455369282081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G013082F02AtanP5 : Rat := ((470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G013082F02AtanP6 : Rat := ((25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G013082F02AtanH6_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 6 0 = q11EdgeS003G013082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082F02AtanH5_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 5 1 = q11EdgeS003G013082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-54254264621350828329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH6)) = q11EdgeS003G013082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F02AtanDown ^ 2) 5 0 q11EdgeS003G013082F02AtanH6 q11EdgeS003G013082F02AtanH5 q11EdgeS003G013082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_398ac6156c0f88e6 : q11EdgeS003G013082F02AtanH4 = N3.frac (207295836864672231947663) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanH4_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 4 2 = q11EdgeS003G013082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH4 = N3.frac (207295836864672231947663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_398ac6156c0f88e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54254264621350828329 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-54254264621350828329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH5) = N3.frac (-54254264621350828329) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-54254264621350828329 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207295836864672231947663 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH5)) = N3.frac (207295836864672231947663) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207295836864672231947663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207295836864672231947663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH5)) = q11EdgeS003G013082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F02AtanDown ^ 2) 4 1 q11EdgeS003G013082F02AtanH5 q11EdgeS003G013082F02AtanH4 q11EdgeS003G013082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13593d884084dcbf : q11EdgeS003G013082F02AtanH3 = N3.frac (3916183734683931662195394680732824585699195895) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanH3_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 3 3 = q11EdgeS003G013082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH3 = N3.frac (3916183734683931662195394680732824585699195895) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_13593d884084dcbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F02AtanH4 = N3.frac (207295836864672231947663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_398ac6156c0f88e6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54254264621350828329 : Int) * (207295836864672231947663 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1249631465351144387841676464755291336193903 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH4) = N3.frac (-1249631465351144387841676464755291336193903) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1249631465351144387841676464755291336193903 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3916183734683931662195394680732824585699195895 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH4)) = N3.frac (3916183734683931662195394680732824585699195895) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3916183734683931662195394680732824585699195895 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3916183734683931662195394680732824585699195895 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH4)) = q11EdgeS003G013082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F02AtanDown ^ 2) 3 2 q11EdgeS003G013082F02AtanH4 q11EdgeS003G013082F02AtanH3 q11EdgeS003G013082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_81000880acecc08d : q11EdgeS003G013082F02AtanH2 = N3.frac (517916624999412956085374413085606827077211850875210530776307064750133) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanH2_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 2 4 = q11EdgeS003G013082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH2 = N3.frac (517916624999412956085374413085606827077211850875210530776307064750133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_81000880acecc08d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F02AtanH3 = N3.frac (3916183734683931662195394680732824585699195895) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_13593d884084dcbf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-54254264621350828329 : Int) * (3916183734683931662195394680732824585699195895 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-212469668647371992393125467904212678060635851739097896987486509455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH3) = N3.frac (-212469668647371992393125467904212678060635851739097896987486509455) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-212469668647371992393125467904212678060635851739097896987486509455 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517916624999412956085374413085606827077211850875210530776307064750133 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH3)) = N3.frac (517916624999412956085374413085606827077211850875210530776307064750133) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517916624999412956085374413085606827077211850875210530776307064750133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517916624999412956085374413085606827077211850875210530776307064750133 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH3)) = q11EdgeS003G013082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F02AtanDown ^ 2) 2 3 q11EdgeS003G013082F02AtanH3 q11EdgeS003G013082F02AtanH2 q11EdgeS003G013082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bfd4ab66d6842847 : q11EdgeS003G013082F02AtanH1 = N3.frac (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanH1_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 1 5 = q11EdgeS003G013082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH1 = N3.frac (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bfd4ab66d6842847
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F02AtanH2 = N3.frac (517916624999412956085374413085606827077211850875210530776307064750133) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_81000880acecc08d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-54254264621350828329 : Int) * (517916624999412956085374413085606827077211850875210530776307064750133 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-28099185624515074313221619348773460209293418933355352773445175346140951907261776962917757 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH2) = N3.frac (-28099185624515074313221619348773460209293418933355352773445175346140951907261776962917757) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-28099185624515074313221619348773460209293418933355352773445175346140951907261776962917757 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH2)) = N3.frac (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH2)) = q11EdgeS003G013082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F02AtanDown ^ 2) 1 4 q11EdgeS003G013082F02AtanH2 q11EdgeS003G013082F02AtanH1 q11EdgeS003G013082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eada23aceca21398 : q11EdgeS003G013082F02AtanH0 = N3.frac (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanH0_exact : hsum (-q11EdgeS003G013082F02AtanDown ^ 2) 0 6 = q11EdgeS003G013082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge8 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (-54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F02AtanH0 = N3.frac (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eada23aceca21398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F02AtanH1 = N3.frac (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bfd4ab66d6842847
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-54254264621350828329 : Int) * (48931880623675026227894809519304341619673077965786524972611794036551377169833504161649246089 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-884921066592404693463783944901097022426452582292740523243042885630488776567220159290988131523667089386171218427 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH1) = N3.frac (-884921066592404693463783944901097022426452582292740523243042885630488776567220159290988131523667089386171218427) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-884921066592404693463783944901097022426452582292740523243042885630488776567220159290988131523667089386171218427 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH1)) = N3.frac (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F02AtanDown ^ 2)) * q11EdgeS003G013082F02AtanH1)) = q11EdgeS003G013082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F02AtanDown ^ 2) 0 5 q11EdgeS003G013082F02AtanH1 q11EdgeS003G013082F02AtanH0 q11EdgeS003G013082F02AtanH1_exact hBridge33
theorem q11EdgeS003G013082F02AtanP0_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_689f6edc67996e68 : q11EdgeS003G013082F02AtanP1 = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanP1_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP1 = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_689f6edc67996e68
  have hBridge2 : q11EdgeS003G013082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge10 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54254264621350828329 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02AtanP0 * (q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54254264621350828329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (54254264621350828329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F02AtanP0 * (q11EdgeS003G013082F02AtanDown ^ 2)) = q11EdgeS003G013082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02AtanDown ^ 2) 0 q11EdgeS003G013082F02AtanP0 q11EdgeS003G013082F02AtanP1 q11EdgeS003G013082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6821596dddc9d376 : q11EdgeS003G013082F02AtanP2 = N3.frac (2943525229603560139637341577134428932241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanP2_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP2 = N3.frac (2943525229603560139637341577134428932241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6821596dddc9d376
  have hBridge2 : q11EdgeS003G013082F02AtanP1 = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_689f6edc67996e68
  have hBridge3 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge10 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54254264621350828329 : Int) * (54254264621350828329 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2943525229603560139637341577134428932241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02AtanP1 * (q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (2943525229603560139637341577134428932241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2943525229603560139637341577134428932241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2943525229603560139637341577134428932241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F02AtanP1 * (q11EdgeS003G013082F02AtanDown ^ 2)) = q11EdgeS003G013082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02AtanDown ^ 2) 1 q11EdgeS003G013082F02AtanP1 q11EdgeS003G013082F02AtanP2 q11EdgeS003G013082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5390ed1d5c5f3fea : q11EdgeS003G013082F02AtanP3 = N3.frac (159698796726534006777243199235056765391029988856328364255289) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanP3_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP3 = N3.frac (159698796726534006777243199235056765391029988856328364255289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5390ed1d5c5f3fea
  have hBridge2 : q11EdgeS003G013082F02AtanP2 = N3.frac (2943525229603560139637341577134428932241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6821596dddc9d376
  have hBridge3 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge10 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2943525229603560139637341577134428932241 : Int) * (54254264621350828329 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (159698796726534006777243199235056765391029988856328364255289 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02AtanP2 * (q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (159698796726534006777243199235056765391029988856328364255289) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159698796726534006777243199235056765391029988856328364255289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (159698796726534006777243199235056765391029988856328364255289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F02AtanP2 * (q11EdgeS003G013082F02AtanDown ^ 2)) = q11EdgeS003G013082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02AtanDown ^ 2) 2 q11EdgeS003G013082F02AtanP2 q11EdgeS003G013082F02AtanP3 q11EdgeS003G013082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f17892a14e3129d8 : q11EdgeS003G013082F02AtanP4 = N3.frac (8664340777312691437846840527730729436295504598380200307353881305937455369282081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanP4_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP4 = N3.frac (8664340777312691437846840527730729436295504598380200307353881305937455369282081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f17892a14e3129d8
  have hBridge2 : q11EdgeS003G013082F02AtanP3 = N3.frac (159698796726534006777243199235056765391029988856328364255289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5390ed1d5c5f3fea
  have hBridge3 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge10 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159698796726534006777243199235056765391029988856328364255289 : Int) * (54254264621350828329 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (8664340777312691437846840527730729436295504598380200307353881305937455369282081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02AtanP3 * (q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (8664340777312691437846840527730729436295504598380200307353881305937455369282081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8664340777312691437846840527730729436295504598380200307353881305937455369282081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (8664340777312691437846840527730729436295504598380200307353881305937455369282081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F02AtanP3 * (q11EdgeS003G013082F02AtanDown ^ 2)) = q11EdgeS003G013082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02AtanDown ^ 2) 3 q11EdgeS003G013082F02AtanP3 q11EdgeS003G013082F02AtanP4 q11EdgeS003G013082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0161174cc97dc84 : q11EdgeS003G013082F02AtanP5 = N3.frac (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanP5_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP5 = N3.frac (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f0161174cc97dc84
  have hBridge2 : q11EdgeS003G013082F02AtanP4 = N3.frac (8664340777312691437846840527730729436295504598380200307353881305937455369282081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f17892a14e3129d8
  have hBridge3 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge10 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8664340777312691437846840527730729436295504598380200307353881305937455369282081 : Int) * (54254264621350828329 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02AtanP4 * (q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F02AtanP4 * (q11EdgeS003G013082F02AtanDown ^ 2)) = q11EdgeS003G013082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02AtanDown ^ 2) 4 q11EdgeS003G013082F02AtanP4 q11EdgeS003G013082F02AtanP5 q11EdgeS003G013082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_651dec247bd6b87f : q11EdgeS003G013082F02AtanP6 = N3.frac (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanP6_exact : (q11EdgeS003G013082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G013082F02AtanP6 = N3.frac (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_651dec247bd6b87f
  have hBridge2 : q11EdgeS003G013082F02AtanP5 = N3.frac (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f0161174cc97dc84
  have hBridge3 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7365749427 : Int) * (7365749427 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54254264621350828329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F02AtanDown ^ 2) = (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanDown) := pow_two q11EdgeS003G013082F02AtanDown
  have hBridge10 : (q11EdgeS003G013082F02AtanDown ^ 2) = N3.frac (54254264621350828329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470077437301883290727454633107922697890403718403328379270624550444270010670633672613273611406872649 : Int) * (54254264621350828329 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F02AtanP5 * (q11EdgeS003G013082F02AtanDown ^ 2)) = N3.frac (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F02AtanP5 * (q11EdgeS003G013082F02AtanDown ^ 2)) = q11EdgeS003G013082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F02AtanDown ^ 2) 5 q11EdgeS003G013082F02AtanP5 q11EdgeS003G013082F02AtanP6 q11EdgeS003G013082F02AtanP5_exact hBridge19
def q11EdgeS003G013082F02AtanSeries : QI := ⟨((1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Rat) / (5005 * 2 ^ 481)), ((1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G013082F02AtanShifted : QI := ⟨((1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Rat) / (5005 * 2 ^ 481)), ((1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G013082F02AtanPositive : QI := ⟨((904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321 : Rat) / (95462799072265625 * 2 ^ 481)), ((904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS003G013082F02AtanValue : QI := ⟨((104264946839 : Rat) / 68719476736), ((834119574713 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8ca65e5ce9e4dce3 : q11EdgeS003G013082F02AtanSeries.lo = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9054d46a1af2d71a : q11EdgeS003G013082F02AtanSeries.hi = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanSeries_exact : atser q11EdgeS003G013082F02AtanRatio = q11EdgeS003G013082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082F02AtanRatio q11EdgeS003G013082F02AtanDown q11EdgeS003G013082F02AtanUp q11EdgeS003G013082F02AtanH0 q11EdgeS003G013082F02AtanP6 q11EdgeS003G013082F02AtanSeries
    q11EdgeS003G013082F02AtanDown_exact q11EdgeS003G013082F02AtanUp_exact q11EdgeS003G013082F02AtanH0_exact q11EdgeS003G013082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02AtanDown = N3.frac (7365749427) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G013082F02AtanUp = N3.frac (58925995417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082F02AtanH0 = N3.frac (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_eada23aceca21398
  have hBridge7 : q11EdgeS003G013082F02AtanP6 = N3.frac (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_651dec247bd6b87f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7365749427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7365749427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7365749427 : Int) * (925004506766163607069685046533327132650162635499323285304399349731227597284616012591837704991687546393923873719813 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (6813351415685287211761785780573322663721488423885950347618637030861962278705747150663353360419517584614080689133332963297151 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanH0) = N3.frac (6813351415685287211761785780573322663721488423885950347618637030861962278705747150663353360419517584614080689133332963297151) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7365749427 : Int) * (25503705675902828798614821237848639806314762391538607657770341575080379721917792403182017691078840641202919499564473521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) = N3.frac (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) / (13 : Rat)) = N3.frac (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6813351415685287211761785780573322663721488423885950347618637030861962278705747150663353360419517584614080689133332963297151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanH0) - ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) / (13 : Rat))) = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6813351415685287211761785780573322663721488423885950347618637030861962278705747150663353360419517584614080689133332963297151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (187853905468657908931076217926391049366092352067116649003599705554242584415658398734842899784767833464764716894644147586862422467 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1673107402795121759860580396667662692761117836469294406630610898640285902980364424919528877466160370670910897879373953159847616114591618861467614787 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanH0) + ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) / (13 : Rat))) = N3.frac (1673107402795121759860580396667662692761117836469294406630610898640285902980364424919528877466160370670910897879373953159847616114591618861467614787) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58925995417 : Int) * 137438953472 - (7365749427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G013082F02AtanUp - q11EdgeS003G013082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1673107402795121759860580396667662692761117836469294406630610898640285902980364424919528877466160370670910897879373953159847616114591618861467614787 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanH0) + ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F02AtanUp - q11EdgeS003G013082F02AtanDown)) = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082F02AtanSeries.lo = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ca65e5ce9e4dce3
  have hBridge52 : q11EdgeS003G013082F02AtanSeries.hi = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9054d46a1af2d71a
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanH0) - ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) / (13 : Rat))) = q11EdgeS003G013082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanH0) + ((q11EdgeS003G013082F02AtanDown * q11EdgeS003G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F02AtanUp - q11EdgeS003G013082F02AtanDown)) = q11EdgeS003G013082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_493fee35b1c62a53 : q11EdgeS003G013082F02AtanShifted.lo = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd87bf0014209757 : q11EdgeS003G013082F02AtanShifted.hi = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanShifted_exact : atanS q11EdgeS003G013082F02AtanReduced = q11EdgeS003G013082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082F02AtanReduced q11EdgeS003G013082F02AtanRatio q11EdgeS003G013082F02AtanIndex q11EdgeS003G013082F02AtanSeries q11EdgeS003G013082F02AtanShifted
    q11EdgeS003G013082F02AtanIndex_exact q11EdgeS003G013082F02AtanRatio_exact q11EdgeS003G013082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02AtanSeries.lo = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ca65e5ce9e4dce3
  have hBridge5 : q11EdgeS003G013082F02AtanSeries.hi = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9054d46a1af2d71a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082F02AtanSeries.lo) = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082F02AtanSeries.hi) = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082F02AtanShifted.lo = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_493fee35b1c62a53
  have hBridge17 : q11EdgeS003G013082F02AtanShifted.hi = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd87bf0014209757
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082F02AtanSeries.lo) = q11EdgeS003G013082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082F02AtanSeries.hi) = q11EdgeS003G013082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_181853456e3f5632 : q11EdgeS003G013082F02AtanPositive.lo = N3.frac (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03e572d1f3fa34bf : q11EdgeS003G013082F02AtanPositive.hi = N3.frac (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F02AtanPositive_exact : atanP q11EdgeS003G013082F02AtanMagnitude = q11EdgeS003G013082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082F02AtanMagnitude q11EdgeS003G013082F02AtanReduced q11EdgeS003G013082F02AtanShifted q11EdgeS003G013082F02AtanPositive
    q11EdgeS003G013082F02AtanReduced_exact q11EdgeS003G013082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02AtanMagnitude = N3.frac (6172223597635887507989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (6172223597635887507989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5841436355160887507988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082F02AtanShifted.lo = N3.frac (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_493fee35b1c62a53
  have hBridge24 : q11EdgeS003G013082F02AtanShifted.hi = N3.frac (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd87bf0014209757
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1673107402823542289666045337973907736967988638769606711398111108731761359596763640833650413452469637927335793548370956446092633462695842932961492547 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F02AtanShifted.hi) = N3.frac (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1673107402795121615213073185801072815832430033148186394739499806960466170208591148152738877409193344841878063608142185291015607238597976977402315197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F02AtanShifted.lo) = N3.frac (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082F02AtanPositive.lo = N3.frac (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_181853456e3f5632
  have hBridge46 : q11EdgeS003G013082F02AtanPositive.hi = N3.frac (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03e572d1f3fa34bf
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F02AtanShifted.hi) = q11EdgeS003G013082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F02AtanShifted.lo) = q11EdgeS003G013082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082F02AtanValue_exact : atanI q11EdgeS003G013082F02AtanArgument = q11EdgeS003G013082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082F02AtanArgument q11EdgeS003G013082F02AtanMagnitude q11EdgeS003G013082F02AtanPositive q11EdgeS003G013082F02AtanValue
    q11EdgeS003G013082F02AtanMagnitude_exact q11EdgeS003G013082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02AtanArgument = N3.frac (6172223597635887507989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (6172223597635887507989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6172223597635887507989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F02AtanPositive.lo = N3.frac (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_181853456e3f5632
  have hBridge10 : q11EdgeS003G013082F02AtanPositive.hi = N3.frac (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03e572d1f3fa34bf
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668239149424 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 521381936855369931004232983347237192884447446960654363494815037522868189785955004392203145487796274368574400490406079493995180929318389469482388599329765873156096 rfl
  have hInt13 : (904316720368826585763801033460076753273618720786867963629258913691161078509825344794717333187732979346037387194792391350684479819519005715743167597271028342765321 : Int) * 1099511627776 < ((1668239149424 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74639772370534194898511086138037974972598058717071642442764330417080294741363069975401378965663553651709633867147026722119516270496897851912811400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS003G013082F02AtanPositive.lo) = N3.frac (1668239149424) 1099511627776 := root129_rdn_cert (1668239149424 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668239149426 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 521384973610124352341177931037954920513557291864187132969096014013541558430456756587967496440028301362626906295011501088760992654057974929590467045711621990121471 rfl
  have hInt17 : (904316720369368667112395997813946197783434080798399188647976272066933115929882132257145643421253593252372818301332242430847031015173383985539087941294701947341047 : Int) * 1099511627776 ≤ (1668239149426 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74636735615779773561566138447320247343488213813538872968483353926406926096861317779637028013431526657657128062541605127353704545757312391804732954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS003G013082F02AtanPositive.hi) = N3.frac (1668239149426) 1099511627776 := root129_rup_cert (1668239149426 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082F02AtanValue.lo = N3.frac (104264946839) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G013082F02AtanValue.hi = N3.frac (834119574713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668239149424 : Int) * 68719476736 = (104264946839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082F02AtanPositive.lo) = q11EdgeS003G013082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668239149426 : Int) * 549755813888 = (834119574713 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082F02AtanPositive.hi) = q11EdgeS003G013082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082F02 : EV := ⟨⟨((3570295590285 : Rat) / 1099511627776), ((892573897613 : Rat) / 274877906944)⟩, ⟨((3485636965943 : Rat) / 2199023255552), ((3485636966011 : Rat) / 2199023255552)⟩, ⟨((104264946839 : Rat) / 68719476736), ((834119574713 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G013082F02AtU_exact : edge q11EdgeS003G013082F02U q11EdgeS003G013082Y = q11EdgeS003G013082F02 := by
  refine q11Edge082_exact q11EdgeS003G013082F02U q11EdgeS003G013082Y q11EdgeS003G013082F02LogArgument q11EdgeS003G013082F02AtanArgument q11EdgeS003G013082F02LogValue q11EdgeS003G013082F02AtanValue q11EdgeS003G013082F02
    q11EdgeS003G013082F02LogArgument_exact q11EdgeS003G013082F02AtanArgument_exact q11EdgeS003G013082F02LogValue_exact q11EdgeS003G013082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F02U = N3.frac (6172223597635887507989) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (6172223597635887507989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6172223597635887507989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082F02LogValue.lo = N3.frac (3485636965943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082F02LogValue.hi = N3.frac (3485636966011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3485636965943 : Int) * (2199023255552 : Int) = (3485636965943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) = N3.frac (3485636965943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3485636966011 : Int) * (2199023255552 : Int) = (3485636966011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) = N3.frac (3485636966011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082F02AtanValue.lo = N3.frac (104264946839) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G013082F02AtanValue.hi = N3.frac (834119574713) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3485636965943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1286613710391 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) - (1 : Rat)) = N3.frac (1286613710391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6172223597635887507989 : Int) * (1286613710391 : Int) * (2785485854429246352254157455360000 : Int) = (7941267504317195882472013944813699 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) - (1 : Rat))) = N3.frac (7941267504317195882472013944813699) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (272020102971606089087320064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (104264946839 : Int) * (272020102971606089087320064 : Int) = (107779732036485243082890625 : Int) * 253338462646683761 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.lo) = N3.frac (107779732036485243082890625) (272020102971606089087320064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (272020102971606089087320064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7941267504317195882472013944813699 : Int) * 272020102971606089087320064 + (107779732036485243082890625 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (9044931960370804771640813944813699 : Int) * 2785485854429246352254157455360000 * 272020102971606089087320064 := rfl
  have hBridge57 : ((q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.lo)) = N3.frac (9044931960370804771640813944813699) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3485636966011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1286613710459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) - (1 : Rat)) = N3.frac (1286613710459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6172223597635887507989 : Int) * (1286613710459 : Int) * (2785485854429246352254157455360000 : Int) = (7941267504736907087111254295356951 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) - (1 : Rat))) = N3.frac (7941267504736907087111254295356951) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (834119574713 : Int) * (2176160823772848712698560512 : Int) = (862237856292915654795859375 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.hi) = N3.frac (862237856292915654795859375) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7941267504736907087111254295356951 : Int) * 2176160823772848712698560512 + (862237856292915654795859375 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (9044931960791839125249954295356951 : Int) * 2785485854429246352254157455360000 * 2176160823772848712698560512 := rfl
  have hBridge77 : ((q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.hi)) = N3.frac (9044931960791839125249954295356951) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3570295590285 : Int) * 2785485854429246352254157455360000 ≤ (9044931960370804771640813944813699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486592024959170429805283376103424 rfl
  have hInt80 : (9044931960370804771640813944813699 : Int) * 1099511627776 < ((3570295590285 : Int)+1) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2298893829470075922448874079256575 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.lo))) = N3.frac (3570295590285) 1099511627776 := root129_rdn_cert (3570295590285 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3570295590452 : Int)-1) * 2785485854429246352254157455360000 < (9044931960791839125249954295356951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1028107676106163253469398198910975 rfl
  have hInt84 : (9044931960791839125249954295356951 : Int) * 1099511627776 ≤ (3570295590452 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757378178323083098784759256449024 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.hi))) = N3.frac (3570295590452) 1099511627776 := root129_rup_cert (3570295590452 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082F02.g.lo = N3.frac (3570295590285) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3570295590285 : Int) * 1099511627776 = (3570295590285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.lo))) = q11EdgeS003G013082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082F02.g.hi = N3.frac (892573897613) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3570295590452 : Int) * 274877906944 = (892573897613 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F02AtanValue.hi))) = q11EdgeS003G013082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082F02.l.lo = N3.frac (3485636965943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3485636965943 : Int) * 2199023255552 = (3485636965943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.lo) = q11EdgeS003G013082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082F02.l.hi = N3.frac (3485636966011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3485636966011 : Int) * 2199023255552 = (3485636966011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F02LogValue.hi) = q11EdgeS003G013082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082F02.a.lo = N3.frac (104264946839) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104264946839 : Int) * 68719476736 = (104264946839 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G013082F02AtanValue.lo = q11EdgeS003G013082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082F02.a.hi = N3.frac (834119574713) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834119574713 : Int) * 549755813888 = (834119574713 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G013082F02AtanValue.hi = q11EdgeS003G013082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082F02_exact : edge (q11EdgeS003G013082X + frequencyEdge 2) q11EdgeS003G013082Y = q11EdgeS003G013082F02 := by
  rw [q11EdgeS003G013082F02U_exact]
  exact q11EdgeS003G013082F02AtU_exact

end Li2Lean.P0.Q11Data
end
