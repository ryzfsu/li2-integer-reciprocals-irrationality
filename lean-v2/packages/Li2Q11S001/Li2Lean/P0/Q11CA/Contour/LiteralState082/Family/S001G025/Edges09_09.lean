/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082F00U : Rat := ((3634105410107048933829 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082F00LogArgument : Rat := ((13227437115840131759862486304013925620601241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082F00AtanArgument : Rat := ((3634105410107048933829 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082F00U_exact : q11EdgeS001G025082X + frequencyEdge 0 = q11EdgeS001G025082F00U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 2 + (1 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (3634105410107048933829 : Int) * 1253160120374639605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G025082X + frequencyEdge 0) = N3.frac (3634105410107048933829) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082F00U = N3.frac (3634105410107048933829) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3634105410107048933829 : Int) * 1253160120374639605000 = (3634105410107048933829 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X + frequencyEdge 0) = q11EdgeS001G025082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082F00LogArgument_exact : q11EdgeS001G025082F00U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082F00LogArgument := by
  have hBridge1 : q11EdgeS001G025082F00U = N3.frac (3634105410107048933829) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3634105410107048933829 : Int) * (3634105410107048933829 : Int) * (1570410287297381224857460033634556025000000 : Int) = (13206722131769322319136861304013925620601241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082F00U * q11EdgeS001G025082F00U) = N3.frac (13206722131769322319136861304013925620601241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00U ^ 2) = (q11EdgeS001G025082F00U * q11EdgeS001G025082F00U) := pow_two q11EdgeS001G025082F00U
  have hBridge8 : (q11EdgeS001G025082F00U ^ 2) = N3.frac (13206722131769322319136861304013925620601241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13206722131769322319136861304013925620601241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (13227437115840131759862486304013925620601241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082F00U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (13227437115840131759862486304013925620601241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082F00LogArgument = N3.frac (13227437115840131759862486304013925620601241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13227437115840131759862486304013925620601241 : Int) * 1570410287297381224857460033634556025000000 = (13227437115840131759862486304013925620601241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082F00U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082F00AtanArgument_exact : q11EdgeS001G025082F00U / q11EdgeS001G025082Y = q11EdgeS001G025082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G025082F00U = N3.frac (3634105410107048933829) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3634105410107048933829 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (3634105410107048933829 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082F00U / q11EdgeS001G025082Y) = N3.frac (3634105410107048933829) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082F00AtanArgument = N3.frac (3634105410107048933829) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634105410107048933829 : Int) * 143927009525000000000 = (3634105410107048933829 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082F00U / q11EdgeS001G025082Y) = q11EdgeS001G025082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082F00LogK : Int := 3
def q11EdgeS001G025082F00LogDown : Rat := ((289409259641 : Rat) / 274877906944)
def q11EdgeS001G025082F00LogUp : Rat := ((1157637038565 : Rat) / 1099511627776)
def q11EdgeS001G025082F00LogY : Rat := ((14531352697 : Rat) / 564287166585)
theorem q11EdgeS001G025082F00LogK_exact : logRed q11EdgeS001G025082F00LogArgument = q11EdgeS001G025082F00LogK := by
  have hBridge1 : q11EdgeS001G025082F00LogArgument = N3.frac (13227437115840131759862486304013925620601241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (557893571535940669655888637402840819672361 : Int) * 13227437115840131759862486304013925620601241 + (-4699091819834526846304752250296338019392058 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082F00LogArgument.num = (13227437115840131759862486304013925620601241 : Int) ∧ q11EdgeS001G025082F00LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (557893571535940669655888637402840819672361) (-4699091819834526846304752250296338019392058) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13227437115840131759862486304013925620601241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13227437115840131759862486304013925620601241 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13227437115840131759862486304013925620601241 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12563282298379049798859680269076448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13227437115840131759862486304013925620601241 : Int) * 1 * (12563282298379049798859680269076448200000000 : Int) = (13227437115840131759862486304013925620601241 : Int) * 1570410287297381224857460033634556025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082F00LogArgument / pow2z (3 : Int)) = N3.frac (13227437115840131759862486304013925620601241) (12563282298379049798859680269076448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12563282298379049798859680269076448200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12563282298379049798859680269076448199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13227437115840131759862486304013925620601241 : Int) * 3 ≤ (4 : Int) * 12563282298379049798859680269076448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10570817845995803915851262164264015938196277 rfl
  have hBridge42 : (q11EdgeS001G025082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12563282298379049798859680269076448200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12563282298379049798859680269076448199999999 rfl
  have hInt45 : (2 : Int) * 12563282298379049798859680269076448200000000 ≤ (13227437115840131759862486304013925620601241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14555746750762295681868098373888880461803723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G025082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13227437115840131759862486304013925620601241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G025082F00LogDown_exact : rdn (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK) = q11EdgeS001G025082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogArgument = N3.frac (13227437115840131759862486304013925620601241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12563282298379049798859680269076448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13227437115840131759862486304013925620601241 : Int) * 1 * (12563282298379049798859680269076448200000000 : Int) = (13227437115840131759862486304013925620601241 : Int) * 1570410287297381224857460033634556025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK) = N3.frac (13227437115840131759862486304013925620601241) (12563282298379049798859680269076448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12563282298379049798859680269076448200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157637038564 : Int) * 12563282298379049798859680269076448200000000 ≤ (13227437115840131759862486304013925620601241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3015318380517727167295200111513106915670016 rfl
  have hInt18 : (13227437115840131759862486304013925620601241 : Int) * 1099511627776 < ((1157637038564 : Int)+1) * 12563282298379049798859680269076448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9547963917861322631564480157563341284329983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK)) = N3.frac (1157637038564) 1099511627776 := root129_rdn_cert (1157637038564 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F00LogDown = N3.frac (289409259641) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157637038564 : Int) * 274877906944 = (289409259641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK)) = q11EdgeS001G025082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F00LogUp_exact : rup (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK) = q11EdgeS001G025082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogArgument = N3.frac (13227437115840131759862486304013925620601241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12563282298379049798859680269076448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13227437115840131759862486304013925620601241 : Int) * 1 * (12563282298379049798859680269076448200000000 : Int) = (13227437115840131759862486304013925620601241 : Int) * 1570410287297381224857460033634556025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK) = N3.frac (13227437115840131759862486304013925620601241) (12563282298379049798859680269076448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12563282298379049798859680269076448200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157637038565 : Int)-1) * 12563282298379049798859680269076448200000000 < (13227437115840131759862486304013925620601241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015318380517727167295200111513106915670015 rfl
  have hInt18 : (13227437115840131759862486304013925620601241 : Int) * 1099511627776 ≤ (1157637038565 : Int) * 12563282298379049798859680269076448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9547963917861322631564480157563341284329984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK)) = N3.frac (1157637038565) 1099511627776 := root129_rup_cert (1157637038565 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F00LogUp = N3.frac (1157637038565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157637038565 : Int) * 1099511627776 = (1157637038565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082F00LogArgument / pow2z q11EdgeS001G025082F00LogK)) = q11EdgeS001G025082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F00LogY_exact : logCoordinate q11EdgeS001G025082F00LogDown = q11EdgeS001G025082F00LogY := by
  have hBridge1 : q11EdgeS001G025082F00LogDown = N3.frac (289409259641) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289409259641 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (14531352697 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082F00LogDown - (1 : Rat)) = N3.frac (14531352697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289409259641 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (564287166585 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082F00LogDown + (1 : Rat)) = N3.frac (564287166585) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14531352697 : Int) * 274877906944 * (564287166585 : Int) = (14531352697 : Int) * 274877906944 * (564287166585 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082F00LogDown - (1 : Rat)) / (q11EdgeS001G025082F00LogDown + (1 : Rat))) = N3.frac (14531352697) (564287166585) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082F00LogDown = ((q11EdgeS001G025082F00LogDown - (1 : Rat)) / (q11EdgeS001G025082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082F00LogDown = N3.frac (14531352697) (564287166585) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt23 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14531352697 : Int) * 564287166585 = (14531352697 : Int) * 564287166585 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082F00LogDown = q11EdgeS001G025082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082F00LogH0 : Rat := ((252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268 : Rat) / 252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125)
def q11EdgeS001G025082F00LogH1 : Rat := ((263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727 : Rat) / 791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125)
def q11EdgeS001G025082F00LogH2 : Rat := ((497424914915439647010516720708236132162855814855893019179280027868143328 : Rat) / 2485946427429428412616766696284958232734724565428694002563612408515828125)
def q11EdgeS001G025082F00LogH3 : Rat := ((1115879872490017678487291653868430154707797092567 : Rat) / 7807130135287596924638106065251094835520465198125)
def q11EdgeS001G025082F00LogH4 : Rat := ((389391167999849380972084 : Rat) / 3502620070097802946184475)
def q11EdgeS001G025082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F00LogP1 : Rat := ((211160211204609173809 : Rat) / 318420006372527540562225)
def q11EdgeS001G025082F00LogP2 : Rat := ((44588634795975153669953141404801571568481 : Rat) / 101391300458280479540754624224040192669096950625)
def q11EdgeS001G025082F00LogP3 : Rat := ((9415345540843299126580435170051662796112648093702681675114129 : Rat) / 32285018538044524839178788263441016009541877473099922111215745565140625)
def q11EdgeS001G025082F00LogP4 : Rat := ((1988146352968846233743040098403404148455953895794277777130597441954045090472647361 : Rat) / 10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625)
def q11EdgeS001G025082F00LogP5 : Rat := ((419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049 : Rat) / 3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625)
def q11EdgeS001G025082F00LogP6 : Rat := ((88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641 : Rat) / 1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625)
theorem q11EdgeS001G025082F00LogH6_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 6 0 = q11EdgeS001G025082F00LogH6 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082F00LogH5_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 5 1 = q11EdgeS001G025082F00LogH5 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211160211204609173809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 318420006372527540562225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH6)) = q11EdgeS001G025082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 5 0 q11EdgeS001G025082F00LogH6 q11EdgeS001G025082F00LogH5 q11EdgeS001G025082F00LogH6_exact hBridge32
theorem q11EdgeS001G025082F00LogH4_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 4 2 = q11EdgeS001G025082F00LogH4 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH4 = N3.frac (389391167999849380972084) (3502620070097802946184475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3502620070097802946184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211160211204609173809 : Int) * (1 : Int) * (3502620070097802946184475 : Int) = (211160211204609173809 : Int) * 318420006372527540562225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH5) = N3.frac (211160211204609173809) (3502620070097802946184475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3502620070097802946184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3502620070097802946184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3502620070097802946184475 + (211160211204609173809 : Int) * 9) * (3502620070097802946184475 : Int) = (389391167999849380972084 : Int) * 9 * 3502620070097802946184475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH5)) = N3.frac (389391167999849380972084) (3502620070097802946184475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3502620070097802946184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3502620070097802946184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389391167999849380972084 : Int) * 3502620070097802946184475 = (389391167999849380972084 : Int) * 3502620070097802946184475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH5)) = q11EdgeS001G025082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 4 1 q11EdgeS001G025082F00LogH5 q11EdgeS001G025082F00LogH4 q11EdgeS001G025082F00LogH5_exact hBridge32
theorem q11EdgeS001G025082F00LogH3_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 3 3 = q11EdgeS001G025082F00LogH3 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH3 = N3.frac (1115879872490017678487291653868430154707797092567) (7807130135287596924638106065251094835520465198125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F00LogH4 = N3.frac (389391167999849380972084) (3502620070097802946184475) := rfl
  have hInt19 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3502620070097802946184475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1115304305041085274948300866464442119360066456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211160211204609173809 : Int) * (389391167999849380972084 : Int) * (1115304305041085274948300866464442119360066456875 : Int) = (82223921276057648427255343426862192532947956 : Int) * 318420006372527540562225 * 3502620070097802946184475 := rfl
  have hBridge23 : ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH4) = N3.frac (82223921276057648427255343426862192532947956) (1115304305041085274948300866464442119360066456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1115304305041085274948300866464442119360066456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7807130135287596924638106065251094835520465198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1115304305041085274948300866464442119360066456875 + (82223921276057648427255343426862192532947956 : Int) * 7) * (7807130135287596924638106065251094835520465198125 : Int) = (1115879872490017678487291653868430154707797092567 : Int) * 7 * 1115304305041085274948300866464442119360066456875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH4)) = N3.frac (1115879872490017678487291653868430154707797092567) (7807130135287596924638106065251094835520465198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7807130135287596924638106065251094835520465198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7807130135287596924638106065251094835520465198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1115879872490017678487291653868430154707797092567 : Int) * 7807130135287596924638106065251094835520465198125 = (1115879872490017678487291653868430154707797092567 : Int) * 7807130135287596924638106065251094835520465198125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH4)) = q11EdgeS001G025082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 3 2 q11EdgeS001G025082F00LogH4 q11EdgeS001G025082F00LogH3 q11EdgeS001G025082F00LogH4_exact hBridge32
theorem q11EdgeS001G025082F00LogH2_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 2 4 = q11EdgeS001G025082F00LogH2 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH2 = N3.frac (497424914915439647010516720708236132162855814855893019179280027868143328) (2485946427429428412616766696284958232734724565428694002563612408515828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F00LogH3 = N3.frac (1115879872490017678487291653868430154707797092567) (7807130135287596924638106065251094835520465198125) := rfl
  have hInt19 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7807130135287596924638106065251094835520465198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211160211204609173809 : Int) * (1115879872490017678487291653868430154707797092567 : Int) * (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) = (235629429553964487163381451244485615910901770154218666557546164977703 : Int) * 318420006372527540562225 * 7807130135287596924638106065251094835520465198125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH3) = N3.frac (235629429553964487163381451244485615910901770154218666557546164977703) (2485946427429428412616766696284958232734724565428694002563612408515828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2485946427429428412616766696284958232734724565428694002563612408515828125 + (235629429553964487163381451244485615910901770154218666557546164977703 : Int) * 5) * (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) = (497424914915439647010516720708236132162855814855893019179280027868143328 : Int) * 5 * 2485946427429428412616766696284958232734724565428694002563612408515828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH3)) = N3.frac (497424914915439647010516720708236132162855814855893019179280027868143328) (2485946427429428412616766696284958232734724565428694002563612408515828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (497424914915439647010516720708236132162855814855893019179280027868143328 : Int) * 2485946427429428412616766696284958232734724565428694002563612408515828125 = (497424914915439647010516720708236132162855814855893019179280027868143328 : Int) * 2485946427429428412616766696284958232734724565428694002563612408515828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH3)) = q11EdgeS001G025082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 2 3 q11EdgeS001G025082F00LogH3 q11EdgeS001G025082F00LogH2 q11EdgeS001G025082F00LogH3_exact hBridge32
theorem q11EdgeS001G025082F00LogH1_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 1 5 = q11EdgeS001G025082F00LogH1 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH1 = N3.frac (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727) (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F00LogH2 = N3.frac (497424914915439647010516720708236132162855814855893019179280027868143328) (2485946427429428412616766696284958232734724565428694002563612408515828125) := rfl
  have hInt19 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2485946427429428412616766696284958232734724565428694002563612408515828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211160211204609173809 : Int) * (497424914915439647010516720708236132162855814855893019179280027868143328 : Int) * (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) = (105036350091978983893366457236603634063624716571070965038979556561886103072277509932875696352 : Int) * 318420006372527540562225 * 2485946427429428412616766696284958232734724565428694002563612408515828125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH2) = N3.frac (105036350091978983893366457236603634063624716571070965038979556561886103072277509932875696352) (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 + (105036350091978983893366457236603634063624716571070965038979556561886103072277509932875696352 : Int) * 3) * (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) = (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727 : Int) * 3 * 791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH2)) = N3.frac (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727) (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727 : Int) * 791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 = (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727 : Int) * 791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH2)) = q11EdgeS001G025082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 1 4 q11EdgeS001G025082F00LogH2 q11EdgeS001G025082F00LogH1 q11EdgeS001G025082F00LogH2_exact hBridge32
theorem q11EdgeS001G025082F00LogH0_exact : hsum (q11EdgeS001G025082F00LogY ^ 2) 0 6 = q11EdgeS001G025082F00LogH0 := by
  have hBridge1 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt2 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge6 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge8 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F00LogH0 = N3.frac (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268) (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F00LogH1 = N3.frac (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727) (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125) := rfl
  have hInt19 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (211160211204609173809 : Int) * (263963395438038868417805382274368612827918517314696802366529119385631270205296357125557531555727 : Int) * (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) = (55738566330982057137700513196187758468632556034820337105673962172663768497182731950785007303404208188511747912354143 : Int) * 318420006372527540562225 * 791575077263840668301736047451396027581564677794377194204470419487208152306672238846873967578125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH1) = N3.frac (55738566330982057137700513196187758468632556034820337105673962172663768497182731950785007303404208188511747912354143) (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 + (55738566330982057137700513196187758468632556034820337105673962172663768497182731950785007303404208188511747912354143 : Int) * 1) * (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) = (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268 : Int) * 1 * 252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH1)) = N3.frac (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268) (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268 : Int) * 252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 = (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268 : Int) * 252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F00LogY ^ 2) * q11EdgeS001G025082F00LogH1)) = q11EdgeS001G025082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 0 5 q11EdgeS001G025082F00LogH1 q11EdgeS001G025082F00LogH0 q11EdgeS001G025082F00LogH1_exact hBridge32
theorem q11EdgeS001G025082F00LogP0_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F00LogP0 := by
  have hBridge1 : q11EdgeS001G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082F00LogP1_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F00LogP1 := by
  have hBridge1 : q11EdgeS001G025082F00LogP1 = N3.frac (211160211204609173809) (318420006372527540562225) := rfl
  have hBridge2 : q11EdgeS001G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt4 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge8 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge10 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (211160211204609173809 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 1 * 318420006372527540562225 := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogP0 * (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211160211204609173809 : Int) * 318420006372527540562225 = (211160211204609173809 : Int) * 318420006372527540562225 := rfl
  have hBridge19 : (q11EdgeS001G025082F00LogP0 * (q11EdgeS001G025082F00LogY ^ 2)) = q11EdgeS001G025082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 0 q11EdgeS001G025082F00LogP0 q11EdgeS001G025082F00LogP1 q11EdgeS001G025082F00LogP0_exact hBridge19
theorem q11EdgeS001G025082F00LogP2_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F00LogP2 := by
  have hBridge1 : q11EdgeS001G025082F00LogP2 = N3.frac (44588634795975153669953141404801571568481) (101391300458280479540754624224040192669096950625) := rfl
  have hBridge2 : q11EdgeS001G025082F00LogP1 = N3.frac (211160211204609173809) (318420006372527540562225) := rfl
  have hBridge3 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt4 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge8 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge10 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge9.trans hBridge8
  have hInt11 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101391300458280479540754624224040192669096950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211160211204609173809 : Int) * (211160211204609173809 : Int) * (101391300458280479540754624224040192669096950625 : Int) = (44588634795975153669953141404801571568481 : Int) * 318420006372527540562225 * 318420006372527540562225 := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogP1 * (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (44588634795975153669953141404801571568481) (101391300458280479540754624224040192669096950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101391300458280479540754624224040192669096950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101391300458280479540754624224040192669096950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44588634795975153669953141404801571568481 : Int) * 101391300458280479540754624224040192669096950625 = (44588634795975153669953141404801571568481 : Int) * 101391300458280479540754624224040192669096950625 := rfl
  have hBridge19 : (q11EdgeS001G025082F00LogP1 * (q11EdgeS001G025082F00LogY ^ 2)) = q11EdgeS001G025082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 1 q11EdgeS001G025082F00LogP1 q11EdgeS001G025082F00LogP2 q11EdgeS001G025082F00LogP1_exact hBridge19
theorem q11EdgeS001G025082F00LogP3_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F00LogP3 := by
  have hBridge1 : q11EdgeS001G025082F00LogP3 = N3.frac (9415345540843299126580435170051662796112648093702681675114129) (32285018538044524839178788263441016009541877473099922111215745565140625) := rfl
  have hBridge2 : q11EdgeS001G025082F00LogP2 = N3.frac (44588634795975153669953141404801571568481) (101391300458280479540754624224040192669096950625) := rfl
  have hBridge3 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt4 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge8 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge10 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge9.trans hBridge8
  have hInt11 : (101391300458280479540754624224040192669096950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32285018538044524839178788263441016009541877473099922111215745565140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44588634795975153669953141404801571568481 : Int) * (211160211204609173809 : Int) * (32285018538044524839178788263441016009541877473099922111215745565140625 : Int) = (9415345540843299126580435170051662796112648093702681675114129 : Int) * 101391300458280479540754624224040192669096950625 * 318420006372527540562225 := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogP2 * (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (9415345540843299126580435170051662796112648093702681675114129) (32285018538044524839178788263441016009541877473099922111215745565140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32285018538044524839178788263441016009541877473099922111215745565140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32285018538044524839178788263441016009541877473099922111215745565140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9415345540843299126580435170051662796112648093702681675114129 : Int) * 32285018538044524839178788263441016009541877473099922111215745565140625 = (9415345540843299126580435170051662796112648093702681675114129 : Int) * 32285018538044524839178788263441016009541877473099922111215745565140625 := rfl
  have hBridge19 : (q11EdgeS001G025082F00LogP2 * (q11EdgeS001G025082F00LogY ^ 2)) = q11EdgeS001G025082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 2 q11EdgeS001G025082F00LogP2 q11EdgeS001G025082F00LogP3 q11EdgeS001G025082F00LogP2_exact hBridge19
theorem q11EdgeS001G025082F00LogP4_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F00LogP4 := by
  have hBridge1 : q11EdgeS001G025082F00LogP4 = N3.frac (1988146352968846233743040098403404148455953895794277777130597441954045090472647361) (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625) := rfl
  have hBridge2 : q11EdgeS001G025082F00LogP3 = N3.frac (9415345540843299126580435170051662796112648093702681675114129) (32285018538044524839178788263441016009541877473099922111215745565140625) := rfl
  have hBridge3 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt4 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge8 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge10 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge9.trans hBridge8
  have hInt11 : (32285018538044524839178788263441016009541877473099922111215745565140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9415345540843299126580435170051662796112648093702681675114129 : Int) * (211160211204609173809 : Int) * (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 : Int) = (1988146352968846233743040098403404148455953895794277777130597441954045090472647361 : Int) * 32285018538044524839178788263441016009541877473099922111215745565140625 * 318420006372527540562225 := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogP3 * (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (1988146352968846233743040098403404148455953895794277777130597441954045090472647361) (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1988146352968846233743040098403404148455953895794277777130597441954045090472647361 : Int) * 10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 = (1988146352968846233743040098403404148455953895794277777130597441954045090472647361 : Int) * 10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 := rfl
  have hBridge19 : (q11EdgeS001G025082F00LogP3 * (q11EdgeS001G025082F00LogY ^ 2)) = q11EdgeS001G025082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 3 q11EdgeS001G025082F00LogP3 q11EdgeS001G025082F00LogP4 q11EdgeS001G025082F00LogP3_exact hBridge19
theorem q11EdgeS001G025082F00LogP5_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F00LogP5 := by
  have hBridge1 : q11EdgeS001G025082F00LogP5 = N3.frac (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049) (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625) := rfl
  have hBridge2 : q11EdgeS001G025082F00LogP4 = N3.frac (1988146352968846233743040098403404148455953895794277777130597441954045090472647361) (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625) := rfl
  have hBridge3 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt4 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge8 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge10 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge9.trans hBridge8
  have hInt11 : (10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1988146352968846233743040098403404148455953895794277777130597441954045090472647361 : Int) * (211160211204609173809 : Int) * (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 : Int) = (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049 : Int) * 10280195808621307380542026590277870488072268542784119405252862590742963016969769335673687890625 * 318420006372527540562225 := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogP4 * (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049) (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049 : Int) * 3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 = (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049 : Int) * 3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 := rfl
  have hBridge19 : (q11EdgeS001G025082F00LogP4 * (q11EdgeS001G025082F00LogY ^ 2)) = q11EdgeS001G025082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 4 q11EdgeS001G025082F00LogP4 q11EdgeS001G025082F00LogP5 q11EdgeS001G025082F00LogP4_exact hBridge19
theorem q11EdgeS001G025082F00LogP6_exact : (q11EdgeS001G025082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F00LogP6 := by
  have hBridge1 : q11EdgeS001G025082F00LogP6 = N3.frac (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641) (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625) := rfl
  have hBridge2 : q11EdgeS001G025082F00LogP5 = N3.frac (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049) (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625) := rfl
  have hBridge3 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hInt4 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge8 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge10 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge9.trans hBridge8
  have hInt11 : (3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (419817403798575029836067789162448315244513131650887617656969986207616990900504306984494204847214168049 : Int) * (211160211204609173809 : Int) * (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 : Int) = (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641 : Int) * 3273420014892027608923825908687718636795238586906067835344516872233463339827085508787020519376721601121459486806640625 * 318420006372527540562225 := rfl
  have hBridge15 : (q11EdgeS001G025082F00LogP5 * (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641) (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641 : Int) * 1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 = (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641 : Int) * 1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 := rfl
  have hBridge19 : (q11EdgeS001G025082F00LogP5 * (q11EdgeS001G025082F00LogY ^ 2)) = q11EdgeS001G025082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00LogY ^ 2) 5 q11EdgeS001G025082F00LogP5 q11EdgeS001G025082F00LogP6 q11EdgeS001G025082F00LogP5_exact hBridge19
def q11EdgeS001G025082F00LogPositive : QI := ⟨((2343011259851 : Rat) / 1099511627776), ((2343011259853 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082F00LogPositive_exact : logPos q11EdgeS001G025082F00LogArgument q11EdgeS001G025082F00LogK = q11EdgeS001G025082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082F00LogArgument q11EdgeS001G025082F00LogK q11EdgeS001G025082F00LogDown q11EdgeS001G025082F00LogUp q11EdgeS001G025082F00LogY q11EdgeS001G025082F00LogH0 q11EdgeS001G025082F00LogP6 q11EdgeS001G025082F00LogPositive
    q11EdgeS001G025082F00LogDown_exact q11EdgeS001G025082F00LogUp_exact q11EdgeS001G025082F00LogY_exact q11EdgeS001G025082F00LogH0_exact q11EdgeS001G025082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00LogDown = N3.frac (289409259641) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G025082F00LogUp = N3.frac (1157637038565) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F00LogY = N3.frac (14531352697) (564287166585) := rfl
  have hBridge7 : q11EdgeS001G025082F00LogH0 = N3.frac (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268) (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125) := rfl
  have hBridge8 : q11EdgeS001G025082F00LogP6 = N3.frac (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641) (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289409259641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289409259640 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (564287166585 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564287166584 rfl
  have hInt15 : (0 : Int) * 564287166585 ≤ (14531352697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14531352697 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G025082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14531352697 : Int) * (252109079713017107944272295482150522791702003747802043658633473124149340935182766908551364999310967494540892232023682268 : Int) * (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) = (3663485955425939137533141346656928914729158881380927334940995267017084541229240602104500230145768830643476127112603685092972876796 : Int) * 564287166585 * 252053341146686125887134594968954335033233371191767223321527799161976677166685584176600579992007563286352380484111328125 := rfl
  have hBridge21 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0) = N3.frac (3663485955425939137533141346656928914729158881380927334940995267017084541229240602104500230145768830643476127112603685092972876796) (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3663485955425939137533141346656928914729158881380927334940995267017084541229240602104500230145768830643476127112603685092972876796 : Int) * (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) = (7326971910851878275066282693313857829458317762761854669881990534034169082458481204209000460291537661286952254225207370185945753592 : Int) * 1 * 142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) = N3.frac (7326971910851878275066282693313857829458317762761854669881990534034169082458481204209000460291537661286952254225207370185945753592) (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (588169166179454754518942637871678436320300337864711810863195693652336905276460923595240537706567353058151256133948019478400927641193405892947799072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14531352697 : Int) * (88648731653477796941381144876101454573471663341516019369272471578568402853986207120117427197358433914953192338785175428641 : Int) * (588169166179454754518942637871678436320300337864711810863195693652336905276460923595240537706567353058151256133948019478400927641193405892947799072265625 : Int) = (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * 564287166585 * 1042322422001878627960579278024443956033550165103497966632204750820962541696718008827903242694419096680139779354943274672596597665176025390625 := rfl
  have hBridge31 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) = N3.frac (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777) (588169166179454754518942637871678436320300337864711810863195693652336905276460923595240537706567353058151256133948019478400927641193405892947799072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (564287166585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14531352697 : Int) * (14531352697 : Int) * (318420006372527540562225 : Int) = (211160211204609173809 : Int) * 564287166585 * 564287166585 := rfl
  have hBridge36 : (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) = N3.frac (211160211204609173809) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G025082F00LogY ^ 2) = (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogY) := pow_two q11EdgeS001G025082F00LogY
  have hBridge38 : (q11EdgeS001G025082F00LogY ^ 2) = N3.frac (211160211204609173809) (318420006372527540562225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 318420006372527540562225 - (211160211204609173809 : Int) * 1) * (318420006372527540562225 : Int) = (318208846161322931388416 : Int) * 1 * 318420006372527540562225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2)) = N3.frac (318208846161322931388416) (318420006372527540562225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (588169166179454754518942637871678436320300337864711810863195693652336905276460923595240537706567353058151256133948019478400927641193405892947799072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (318420006372527540562225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (587779121826496635821264429092779811278816316740926700127530265110333155290955877763016435192782790704013051536585000466715694966531050543513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318208846161322931388416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * 318420006372527540562225 * (587779121826496635821264429092779811278816316740926700127530265110333155290955877763016435192782790704013051536585000466715694966531050543513600000000000 : Int) = (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * 588169166179454754518942637871678436320300337864711810863195693652336905276460923595240537706567353058151256133948019478400927641193405892947799072265625 * (318208846161322931388416 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))) = N3.frac (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777) (587779121826496635821264429092779811278816316740926700127530265110333155290955877763016435192782790704013051536585000466715694966531050543513600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (587779121826496635821264429092779811278816316740926700127530265110333155290955877763016435192782790704013051536585000466715694966531050543513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * (293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 : Int) = (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * 1 * 587779121826496635821264429092779811278816316740926700127530265110333155290955877763016435192782790704013051536585000466715694966531050543513600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2)))) = N3.frac (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777) (293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G025082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G025082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G025082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G025082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1157637038565 : Int) * 274877906944 - (289409259641 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G025082F00LogUp - q11EdgeS001G025082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157637038564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289409259641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1157637038564 : Int) = (1 : Int) * 1099511627776 * (289409259641 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G025082F00LogUp - q11EdgeS001G025082F00LogDown) / q11EdgeS001G025082F00LogDown) = N3.frac (1) (1157637038564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7543165396773373493039560173357340911411476064841892651636638402249275492900600431292044251640712480701500828052840839322851418737148481975091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7326971910851878275066282693313857829458317762761854669881990534034169082458481204209000460291537661286952254225207370185945753592 : Int) * 293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 - (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * 142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125) * (7543165396773373493039560173357340911411476064841892651636638402249275492900600431292044251640712480701500828052840839322851418737148481975091200000000000 : Int) = (388584546268099941583690096575097009608331398397402847500420456463103310573240666717977976136984113989130386960099439386836555184803147903274173819065769 : Int) * 142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 * 293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) = N3.frac (388584546268099941583690096575097009608331398397402847500420456463103310573240666717977976136984113989130386960099439386836555184803147903274173819065769) (7543165396773373493039560173357340911411476064841892651636638402249275492900600431292044251640712480701500828052840839322851418737148481975091200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G025082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7543165396773373493039560173357340911411476064841892651636638402249275492900600431292044251640712480701500828052840839322851418737148481975091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (73663724577864975517964454817942782338002695945721607926139046896965580985357426086836369644928832819350594023953523821512220886104965644288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((388584546268099941583690096575097009608331398397402847500420456463103310573240666717977976136984113989130386960099439386836555184803147903274173819065769 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7543165396773373493039560173357340911411476064841892651636638402249275492900600431292044251640712480701500828052840839322851418737148481975091200000000000) * (73663724577864975517964454817942782338002695945721607926139046896965580985357426086836369644928832819350594023953523821512220886104965644288000000000000000000000 : Int) = (156974179961723779249850341468210750156399550872962140757149851016339887209163764828100354985269696330884027626169732058830354480041290016998927488114810906370913 : Int) * 7543165396773373493039560173357340911411476064841892651636638402249275492900600431292044251640712480701500828052840839322851418737148481975091200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogK : Rat) * L2.lo)) = N3.frac (156974179961723779249850341468210750156399550872962140757149851016339887209163764828100354985269696330884027626169732058830354480041290016998927488114810906370913) (73663724577864975517964454817942782338002695945721607926139046896965580985357426086836369644928832819350594023953523821512220886104965644288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7326971910851878275066282693313857829458317762761854669881990534034169082458481204209000460291537661286952254225207370185945753592 : Int) * 293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 + (1288185985798393854013757250500284602761840439750814840130381768801085808211254968035718978661035629945751340120965696668600526394777 : Int) * 142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125) * (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 : Int) = (233150727760859964989890186307648736468622562353850474265316959422187083419960158509860228575097121408978376718819561034431074386607632199357400504398593 : Int) * 142230465703945908839181800099562837756156060840869891126977854222422756626242274050579451540957589832745855783249031959357470703125 * 293889560913248317910632214546389905639408158370463350063765132555166577645477938881508217596391395352006525768292500233357847483265525271756800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) = N3.frac (233150727760859964989890186307648736468622562353850474265316959422187083419960158509860228575097121408978376718819561034431074386607632199357400504398593) (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157637038564 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((233150727760859964989890186307648736468622562353850474265316959422187083419960158509860228575097121408978376718819561034431074386607632199357400504398593 : Int) * 1157637038564 + (1 : Int) * 4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000) * (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 : Int) = (233150727764769566261527289005999348659509166719032197810812783054708366410050150507273846894584533851973766497089164621430031550697866681553880504398593 : Int) * 4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 * 1157637038564 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogUp - q11EdgeS001G025082F00LogDown) / q11EdgeS001G025082F00LogDown)) = N3.frac (233150727764769566261527289005999348659509166719032197810812783054708366410050150507273846894584533851973766497089164621430031550697866681553880504398593) (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G025082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (220991173733594926553893364453828347014008087837164823778417140690896742956072278260509108934786498458051782071860571464536662658314896932864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((233150727764769566261527289005999348659509166719032197810812783054708366410050150507273846894584533851973766497089164621430031550697866681553880504398593 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000) * (220991173733594926553893364453828347014008087837164823778417140690896742956072278260509108934786498458051782071860571464536662658314896932864000000000000000000000 : Int) = (470922539885362236251742964286230551991756344806026739798358789674681858250491865753858474970438734804899212467082574274859754842971091313221904962717772507567581 : Int) * 4525899238064024095823736104014404546846885638905135590981983041349565295740360258775226550984427488420900496831704503593710851242289089185054720000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogUp - q11EdgeS001G025082F00LogDown) / q11EdgeS001G025082F00LogDown)) + ((q11EdgeS001G025082F00LogK : Rat) * L2.hi)) = N3.frac (470922539885362236251742964286230551991756344806026739798358789674681858250491865753858474970438734804899212467082574274859754842971091313221904962717772507567581) (220991173733594926553893364453828347014008087837164823778417140690896742956072278260509108934786498458051782071860571464536662658314896932864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (73663724577864975517964454817942782338002695945721607926139046896965580985357426086836369644928832819350594023953523821512220886104965644288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343011259851 : Int) * 73663724577864975517964454817942782338002695945721607926139046896965580985357426086836369644928832819350594023953523821512220886104965644288000000000000000000000 ≤ (156974179961723779249850341468210750156399550872962140757149851016339887209163764828100354985269696330884027626169732058830354480041290016998927488114810906370913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17184461776272586077350376888948820946250670378950177068059265537419970643982767085482197833920320600257791154046134643501755831090671022218633238320481449279488 rfl
  have hInt114 : (156974179961723779249850341468210750156399550872962140757149851016339887209163764828100354985269696330884027626169732058830354480041290016998927488114810906370913 : Int) * 1099511627776 < ((2343011259851 : Int)+1) * 73663724577864975517964454817942782338002695945721607926139046896965580985357426086836369644928832819350594023953523821512220886104965644288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56479262801592389440614077928993961391752025566771430858079781359545610341374659001354171811008512219092802869907389178010465055014294622069366761679518550720511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogK : Rat) * L2.lo))) = N3.frac (2343011259851) 1099511627776 := root129_rdn_cert (2343011259851 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (220991173733594926553893364453828347014008087837164823778417140690896742956072278260509108934786498458051782071860571464536662658314896932864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343011259853 : Int)-1) * 220991173733594926553893364453828347014008087837164823778417140690896742956072278260509108934786498458051782071860571464536662658314896932864000000000000000000000 < (470922539885362236251742964286230551991756344806026739798358789674681858250491865753858474970438734804899212467082574274859754842971091313221904962717772507567581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40457334480282954881438981837285435377352061829163151917160038784491486944842783264023325377157593658649713946745167005533815902538894081262642680492263636729855 rfl
  have hInt118 : (470922539885362236251742964286230551991756344806026739798358789674681858250491865753858474970438734804899212467082574274859754842971091313221904962717772507567581 : Int) * 1099511627776 ≤ (2343011259853 : Int) * 220991173733594926553893364453828347014008087837164823778417140690896742956072278260509108934786498458051782071860571464536662658314896932864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180533839253311971672454382616542911636656026008001671861257101906405256011229494996485783557628904799402068125115404459002846755776002851601357319507736363270144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogUp - q11EdgeS001G025082F00LogDown) / q11EdgeS001G025082F00LogDown)) + ((q11EdgeS001G025082F00LogK : Rat) * L2.hi))) = N3.frac (2343011259853) 1099511627776 := root129_rup_cert (2343011259853 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G025082F00LogPositive.lo = N3.frac (2343011259851) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G025082F00LogPositive.hi = N3.frac (2343011259853) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343011259851 : Int) * 1099511627776 = (2343011259851 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogK : Rat) * L2.lo))) = q11EdgeS001G025082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343011259853 : Int) * 1099511627776 = (2343011259853 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082F00LogY * q11EdgeS001G025082F00LogP6) / ((1 : Rat) - (q11EdgeS001G025082F00LogY ^ 2))))) + ((q11EdgeS001G025082F00LogUp - q11EdgeS001G025082F00LogDown) / q11EdgeS001G025082F00LogDown)) + ((q11EdgeS001G025082F00LogK : Rat) * L2.hi))) = q11EdgeS001G025082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G025082F00LogValue : QI := ⟨((2343011259851 : Rat) / 1099511627776), ((2343011259853 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082F00LogValue_exact : logI q11EdgeS001G025082F00LogArgument = q11EdgeS001G025082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082F00LogArgument q11EdgeS001G025082F00LogK q11EdgeS001G025082F00LogPositive q11EdgeS001G025082F00LogValue q11EdgeS001G025082F00LogK_exact q11EdgeS001G025082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00LogArgument = N3.frac (13227437115840131759862486304013925620601241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (13227437115840131759862486304013925620601241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13227437115840131759862486304013925620601240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F00LogPositive.lo = N3.frac (2343011259851) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082F00LogPositive.hi = N3.frac (2343011259853) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082F00LogValue.lo = N3.frac (2343011259851) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082F00LogValue.hi = N3.frac (2343011259853) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343011259851 : Int) * 1099511627776 = (2343011259851 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082F00LogPositive.lo = q11EdgeS001G025082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2343011259853 : Int) * 1099511627776 = (2343011259853 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082F00LogPositive.hi = q11EdgeS001G025082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082F00AtanMagnitude : Rat := ((3634105410107048933829 : Rat) / 143927009525000000000)
def q11EdgeS001G025082F00AtanReduced : Rat := ((143927009525000000000 : Rat) / 3634105410107048933829)
def q11EdgeS001G025082F00AtanRatio : Rat := ((143927009525000000000 : Rat) / 3634105410107048933829)
def q11EdgeS001G025082F00AtanDown : Rat := ((21772816507 : Rat) / 549755813888)
def q11EdgeS001G025082F00AtanUp : Rat := ((43545633015 : Rat) / 1099511627776)
def q11EdgeS001G025082F00AtanIndex : Nat := 0
theorem q11EdgeS001G025082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082F00AtanArgument = q11EdgeS001G025082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082F00AtanArgument = N3.frac (3634105410107048933829) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (3634105410107048933829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634105410107048933829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082F00AtanMagnitude = N3.frac (3634105410107048933829) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3634105410107048933829 : Int) * 143927009525000000000 = (3634105410107048933829 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082F00AtanArgument = q11EdgeS001G025082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082F00AtanMagnitude = q11EdgeS001G025082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G025082F00AtanMagnitude = N3.frac (3634105410107048933829) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (3634105410107048933829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3490178400582048933828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (3634105410107048933829 : Int) = (143927009525000000000 : Int) * 1 * (3634105410107048933829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082F00AtanMagnitude) = N3.frac (143927009525000000000) (3634105410107048933829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082F00AtanReduced = N3.frac (143927009525000000000) (3634105410107048933829) := rfl
  have hInt14 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 3634105410107048933829 = (143927009525000000000 : Int) * 3634105410107048933829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082F00AtanMagnitude) = q11EdgeS001G025082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082F00AtanIndex_exact : atIdx q11EdgeS001G025082F00AtanReduced = q11EdgeS001G025082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G025082F00AtanReduced = N3.frac (143927009525000000000) (3634105410107048933829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3634105410107048933829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634105410107048933828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 3634105410107048933829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2482689333907048933828 rfl
  have hBridge13 : q11EdgeS001G025082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082F00AtanIndex]
theorem q11EdgeS001G025082F00AtanRatio_exact : (q11EdgeS001G025082F00AtanReduced - (q11EdgeS001G025082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082F00AtanReduced * ((q11EdgeS001G025082F00AtanIndex : Rat) / 4)) = q11EdgeS001G025082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G025082F00AtanReduced = N3.frac (143927009525000000000) (3634105410107048933829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 3634105410107048933829) * (3634105410107048933829 : Int) = (143927009525000000000 : Int) * 3634105410107048933829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082F00AtanReduced - ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (3634105410107048933829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3634105410107048933829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082F00AtanReduced * ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082F00AtanReduced * ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (3634105410107048933829 : Int) = (143927009525000000000 : Int) * 3634105410107048933829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F00AtanReduced - ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F00AtanReduced * ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (3634105410107048933829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082F00AtanRatio = N3.frac (143927009525000000000) (3634105410107048933829) := rfl
  have hInt35 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3634105410107048933829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 3634105410107048933829 = (143927009525000000000 : Int) * 3634105410107048933829 := rfl
  have hBridge38 : ((q11EdgeS001G025082F00AtanReduced - ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F00AtanReduced * ((q11EdgeS001G025082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082F00AtanDown_exact : rdn q11EdgeS001G025082F00AtanRatio = q11EdgeS001G025082F00AtanDown := by
  have hBridge1 : q11EdgeS001G025082F00AtanRatio = N3.frac (143927009525000000000) (3634105410107048933829) := rfl
  have hInt2 : 0 < (3634105410107048933829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43545633014 : Int) * 3634105410107048933829 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051087239342396169394 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((43545633014 : Int)+1) * 3634105410107048933829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2583018170764652764434 rfl
  have hBridge5 : (rdn q11EdgeS001G025082F00AtanRatio) = N3.frac (43545633014) 1099511627776 := root129_rdn_cert (43545633014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43545633014 : Int) * 549755813888 = (21772816507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082F00AtanRatio) = q11EdgeS001G025082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082F00AtanUp_exact : rup q11EdgeS001G025082F00AtanRatio = q11EdgeS001G025082F00AtanUp := by
  have hBridge1 : q11EdgeS001G025082F00AtanRatio = N3.frac (143927009525000000000) (3634105410107048933829) := rfl
  have hInt2 : 0 < (3634105410107048933829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43545633015 : Int)-1) * 3634105410107048933829 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051087239342396169393 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (43545633015 : Int) * 3634105410107048933829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2583018170764652764435 rfl
  have hBridge5 : (rup q11EdgeS001G025082F00AtanRatio) = N3.frac (43545633015) 1099511627776 := root129_rup_cert (43545633015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F00AtanUp = N3.frac (43545633015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43545633015 : Int) * 1099511627776 = (43545633015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082F00AtanRatio) = q11EdgeS001G025082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082F00AtanH0 : Rat := ((8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G025082F00AtanH1 : Rat := ((9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G025082F00AtanH2 : Rat := ((19110232469707073685727432320745493970330123422369908915648694054256601837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G025082F00AtanH3 : Rat := ((9032023402763552552386602564849819012576676926415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G025082F00AtanH4 : Rat := ((3320279504092402805312543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G025082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F00AtanP1 : Rat := ((474055538647491681049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G025082F00AtanP2 : Rat := ((224728653722363478839661675751659945740401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G025082F00AtanP3 : Rat := ((106533862989880655371459171675730988337879263310390370445360649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G025082F00AtanP4 : Rat := ((50502967803865952673871338296124945824173223902446426655937111693812575424083640801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G025082F00AtanP5 : Rat := ((23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G025082F00AtanP6 : Rat := ((11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G025082F00AtanH6_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 6 0 = q11EdgeS001G025082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082F00AtanH5_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 5 1 = q11EdgeS001G025082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-474055538647491681049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH6)) = q11EdgeS001G025082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F00AtanDown ^ 2) 5 0 q11EdgeS001G025082F00AtanH6 q11EdgeS001G025082F00AtanH5 q11EdgeS001G025082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75b3de1663701732 : q11EdgeS001G025082F00AtanH4 = N3.frac (3320279504092402805312543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanH4_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 4 2 = q11EdgeS001G025082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH4 = N3.frac (3320279504092402805312543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75b3de1663701732
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-474055538647491681049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-474055538647491681049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH5) = N3.frac (-474055538647491681049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-474055538647491681049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320279504092402805312543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH5)) = N3.frac (3320279504092402805312543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320279504092402805312543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320279504092402805312543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH5)) = q11EdgeS001G025082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F00AtanDown ^ 2) 4 1 q11EdgeS001G025082F00AtanH5 q11EdgeS001G025082F00AtanH4 q11EdgeS001G025082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_567e6ce7a6d6e7c4 : q11EdgeS001G025082F00AtanH3 = N3.frac (9032023402763552552386602564849819012576676926415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanH3_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 3 3 = q11EdgeS001G025082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH3 = N3.frac (9032023402763552552386602564849819012576676926415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_567e6ce7a6d6e7c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F00AtanH4 = N3.frac (3320279504092402805312543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75b3de1663701732
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-474055538647491681049 : Int) * (3320279504092402805312543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1573996888772750571242476797454595934915097607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH4) = N3.frac (-1573996888772750571242476797454595934915097607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1573996888772750571242476797454595934915097607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032023402763552552386602564849819012576676926415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH4)) = N3.frac (9032023402763552552386602564849819012576676926415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032023402763552552386602564849819012576676926415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032023402763552552386602564849819012576676926415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH4)) = q11EdgeS001G025082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F00AtanDown ^ 2) 3 2 q11EdgeS001G025082F00AtanH4 q11EdgeS001G025082F00AtanH3 q11EdgeS001G025082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5864c023cbef8951 : q11EdgeS001G025082F00AtanH2 = N3.frac (19110232469707073685727432320745493970330123422369908915648694054256601837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanH2_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 2 4 = q11EdgeS001G025082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH2 = N3.frac (19110232469707073685727432320745493970330123422369908915648694054256601837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5864c023cbef8951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F00AtanH3 = N3.frac (9032023402763552552386602564849819012576676926415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_567e6ce7a6d6e7c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-474055538647491681049 : Int) * (9032023402763552552386602564849819012576676926415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4281680719273826608342185897284116772870129697280523052364618823009335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH3) = N3.frac (-4281680719273826608342185897284116772870129697280523052364618823009335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4281680719273826608342185897284116772870129697280523052364618823009335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110232469707073685727432320745493970330123422369908915648694054256601837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH3)) = N3.frac (19110232469707073685727432320745493970330123422369908915648694054256601837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110232469707073685727432320745493970330123422369908915648694054256601837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110232469707073685727432320745493970330123422369908915648694054256601837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH3)) = q11EdgeS001G025082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F00AtanDown ^ 2) 2 3 q11EdgeS001G025082F00AtanH3 q11EdgeS001G025082F00AtanH2 q11EdgeS001G025082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ddb81356f647b3c0 : q11EdgeS001G025082F00AtanH1 = N3.frac (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanH1_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 1 5 = q11EdgeS001G025082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH1 = N3.frac (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ddb81356f647b3c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F00AtanH2 = N3.frac (19110232469707073685727432320745493970330123422369908915648694054256601837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5864c023cbef8951
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-474055538647491681049 : Int) * (19110232469707073685727432320745493970330123422369908915648694054256601837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-9059311547105772065540976959547761176954477944338913350252779654194400229402921643445391487013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH2) = N3.frac (-9059311547105772065540976959547761176954477944338913350252779654194400229402921643445391487013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-9059311547105772065540976959547761176954477944338913350252779654194400229402921643445391487013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH2)) = N3.frac (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH2)) = q11EdgeS001G025082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F00AtanDown ^ 2) 1 4 q11EdgeS001G025082F00AtanH2 q11EdgeS001G025082F00AtanH1 q11EdgeS001G025082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_add81cb3587c75a3 : q11EdgeS001G025082F00AtanH0 = N3.frac (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanH0_exact : hsum (-q11EdgeS001G025082F00AtanDown ^ 2) 0 6 = q11EdgeS001G025082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge8 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (-474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F00AtanH0 = N3.frac (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_add81cb3587c75a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F00AtanH1 = N3.frac (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ddb81356f647b3c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-474055538647491681049 : Int) * (9627913448174187763740123361422611193378216316281965576059251349387461003194971434905465586683867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4564165695725643561605420047199822917499895491015010650742818478635653121366920663869386482126381795725402073157936483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH1) = N3.frac (-4564165695725643561605420047199822917499895491015010650742818478635653121366920663869386482126381795725402073157936483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4564165695725643561605420047199822917499895491015010650742818478635653121366920663869386482126381795725402073157936483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH1)) = N3.frac (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F00AtanDown ^ 2)) * q11EdgeS001G025082F00AtanH1)) = q11EdgeS001G025082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F00AtanDown ^ 2) 0 5 q11EdgeS001G025082F00AtanH1 q11EdgeS001G025082F00AtanH0 q11EdgeS001G025082F00AtanH1_exact hBridge33
theorem q11EdgeS001G025082F00AtanP0_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_856514f69bd101bf : q11EdgeS001G025082F00AtanP1 = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanP1_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP1 = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_856514f69bd101bf
  have hBridge2 : q11EdgeS001G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge10 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (474055538647491681049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00AtanP0 * (q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474055538647491681049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (474055538647491681049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F00AtanP0 * (q11EdgeS001G025082F00AtanDown ^ 2)) = q11EdgeS001G025082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00AtanDown ^ 2) 0 q11EdgeS001G025082F00AtanP0 q11EdgeS001G025082F00AtanP1 q11EdgeS001G025082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_362ddc3007b33366 : q11EdgeS001G025082F00AtanP2 = N3.frac (224728653722363478839661675751659945740401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanP2_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP2 = N3.frac (224728653722363478839661675751659945740401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_362ddc3007b33366
  have hBridge2 : q11EdgeS001G025082F00AtanP1 = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_856514f69bd101bf
  have hBridge3 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge10 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474055538647491681049 : Int) * (474055538647491681049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (224728653722363478839661675751659945740401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00AtanP1 * (q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (224728653722363478839661675751659945740401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224728653722363478839661675751659945740401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (224728653722363478839661675751659945740401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F00AtanP1 * (q11EdgeS001G025082F00AtanDown ^ 2)) = q11EdgeS001G025082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00AtanDown ^ 2) 1 q11EdgeS001G025082F00AtanP1 q11EdgeS001G025082F00AtanP2 q11EdgeS001G025082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7028002055ba5fc7 : q11EdgeS001G025082F00AtanP3 = N3.frac (106533862989880655371459171675730988337879263310390370445360649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanP3_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP3 = N3.frac (106533862989880655371459171675730988337879263310390370445360649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7028002055ba5fc7
  have hBridge2 : q11EdgeS001G025082F00AtanP2 = N3.frac (224728653722363478839661675751659945740401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_362ddc3007b33366
  have hBridge3 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge10 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224728653722363478839661675751659945740401 : Int) * (474055538647491681049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (106533862989880655371459171675730988337879263310390370445360649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00AtanP2 * (q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (106533862989880655371459171675730988337879263310390370445360649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106533862989880655371459171675730988337879263310390370445360649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (106533862989880655371459171675730988337879263310390370445360649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F00AtanP2 * (q11EdgeS001G025082F00AtanDown ^ 2)) = q11EdgeS001G025082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00AtanDown ^ 2) 2 q11EdgeS001G025082F00AtanP2 q11EdgeS001G025082F00AtanP3 q11EdgeS001G025082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad7401e630a9299b : q11EdgeS001G025082F00AtanP4 = N3.frac (50502967803865952673871338296124945824173223902446426655937111693812575424083640801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanP4_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP4 = N3.frac (50502967803865952673871338296124945824173223902446426655937111693812575424083640801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad7401e630a9299b
  have hBridge2 : q11EdgeS001G025082F00AtanP3 = N3.frac (106533862989880655371459171675730988337879263310390370445360649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7028002055ba5fc7
  have hBridge3 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge10 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106533862989880655371459171675730988337879263310390370445360649 : Int) * (474055538647491681049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (50502967803865952673871338296124945824173223902446426655937111693812575424083640801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00AtanP3 * (q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (50502967803865952673871338296124945824173223902446426655937111693812575424083640801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50502967803865952673871338296124945824173223902446426655937111693812575424083640801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (50502967803865952673871338296124945824173223902446426655937111693812575424083640801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F00AtanP3 * (q11EdgeS001G025082F00AtanDown ^ 2)) = q11EdgeS001G025082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00AtanDown ^ 2) 3 q11EdgeS001G025082F00AtanP3 q11EdgeS001G025082F00AtanP4 q11EdgeS001G025082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d4d37b650ffecec4 : q11EdgeS001G025082F00AtanP5 = N3.frac (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanP5_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP5 = N3.frac (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d4d37b650ffecec4
  have hBridge2 : q11EdgeS001G025082F00AtanP4 = N3.frac (50502967803865952673871338296124945824173223902446426655937111693812575424083640801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad7401e630a9299b
  have hBridge3 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge10 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50502967803865952673871338296124945824173223902446426655937111693812575424083640801 : Int) * (474055538647491681049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00AtanP4 * (q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F00AtanP4 * (q11EdgeS001G025082F00AtanDown ^ 2)) = q11EdgeS001G025082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00AtanDown ^ 2) 4 q11EdgeS001G025082F00AtanP4 q11EdgeS001G025082F00AtanP5 q11EdgeS001G025082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea00848580f298cd : q11EdgeS001G025082F00AtanP6 = N3.frac (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanP6_exact : (q11EdgeS001G025082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G025082F00AtanP6 = N3.frac (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea00848580f298cd
  have hBridge2 : q11EdgeS001G025082F00AtanP5 = N3.frac (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d4d37b650ffecec4
  have hBridge3 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21772816507 : Int) * (21772816507 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (474055538647491681049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F00AtanDown ^ 2) = (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanDown) := pow_two q11EdgeS001G025082F00AtanDown
  have hBridge10 : (q11EdgeS001G025082F00AtanDown ^ 2) = N3.frac (474055538647491681049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23941211605558604195983305236610343799996603596506673829726713157292215700881928730192826600619774880249 : Int) * (474055538647491681049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F00AtanP5 * (q11EdgeS001G025082F00AtanDown ^ 2)) = N3.frac (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F00AtanP5 * (q11EdgeS001G025082F00AtanDown ^ 2)) = q11EdgeS001G025082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F00AtanDown ^ 2) 5 q11EdgeS001G025082F00AtanP5 q11EdgeS001G025082F00AtanP6 q11EdgeS001G025082F00AtanP5_exact hBridge19
def q11EdgeS001G025082F00AtanSeries : QI := ⟨((57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Rat) / (3465 * 2 ^ 507)), ((57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G025082F00AtanShifted : QI := ⟨((57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Rat) / (3465 * 2 ^ 507)), ((57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G025082F00AtanPositive : QI := ⟨((42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517 : Rat) / (66089630126953125 * 2 ^ 507)), ((42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS001G025082F00AtanValue : QI := ⟨((1683585939133 : Rat) / 1099511627776), ((1683585939135 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_562dc185cf77d8c4 : q11EdgeS001G025082F00AtanSeries.lo = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5fe173d401c1535 : q11EdgeS001G025082F00AtanSeries.hi = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanSeries_exact : atser q11EdgeS001G025082F00AtanRatio = q11EdgeS001G025082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082F00AtanRatio q11EdgeS001G025082F00AtanDown q11EdgeS001G025082F00AtanUp q11EdgeS001G025082F00AtanH0 q11EdgeS001G025082F00AtanP6 q11EdgeS001G025082F00AtanSeries
    q11EdgeS001G025082F00AtanDown_exact q11EdgeS001G025082F00AtanUp_exact q11EdgeS001G025082F00AtanH0_exact q11EdgeS001G025082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00AtanDown = N3.frac (21772816507) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082F00AtanUp = N3.frac (43545633015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F00AtanH0 = N3.frac (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_add81cb3587c75a3
  have hBridge7 : q11EdgeS001G025082F00AtanP6 = N3.frac (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea00848580f298cd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21772816507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21772816507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21772816507 : Int) * (8733224728416714066553394512560647974496983085127402442433470726846895606925854504523358298201152510709552421057281579677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (190146899526212024002952844639963695057744028337561694096647588690793376732181028481166481722149481791601437235777794770538421328239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanH0) = N3.frac (190146899526212024002952844639963695057744028337561694096647588690793376732181028481166481722149481791601437235777794770538421328239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21772816507 : Int) * (11349463963546663251488892146502789187664470521756341686134202940709124227770192895755169043275481771851587451446367677701201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (247109796331110435906787643254518590746722104553511378895794986804759562271908483683272274776003806870547851217005535198243964946524907 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) = N3.frac (247109796331110435906787643254518590746722104553511378895794986804759562271908483683272274776003806870547851217005535198243964946524907) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (247109796331110435906787643254518590746722104553511378895794986804759562271908483683272274776003806870547851217005535198243964946524907 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (19008445871623879685137511019578353134363238811808567607368845138827658636300652591020944213538754374657527016692733476787997303578839 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) / (13 : Rat)) = N3.frac (19008445871623879685137511019578353134363238811808567607368845138827658636300652591020944213538754374657527016692733476787997303578839) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((190146899526212024002952844639963695057744028337561694096647588690793376732181028481166481722149481791601437235777794770538421328239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (19008445871623879685137511019578353134363238811808567607368845138827658636300652591020944213538754374657527016692733476787997303578839 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanH0) - ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) / (13 : Rat))) = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((190146899526212024002952844639963695057744028337561694096647588690793376732181028481166481722149481791601437235777794770538421328239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (19008445871623879685137511019578353134363238811808567607368845138827658636300652591020944213538754374657527016692733476787997303578839 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (57468374089226603819402087621770056334568948945375512675684306354007104565091992318472203012874909203243674131551891559211322078834964081785475573019803151 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanH0) + ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) / (13 : Rat))) = N3.frac (57468374089226603819402087621770056334568948945375512675684306354007104565091992318472203012874909203243674131551891559211322078834964081785475573019803151) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43545633015 : Int) * 549755813888 - (21772816507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G025082F00AtanUp - q11EdgeS001G025082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((57468374089226603819402087621770056334568948945375512675684306354007104565091992318472203012874909203243674131551891559211322078834964081785475573019803151 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanH0) + ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F00AtanUp - q11EdgeS001G025082F00AtanDown)) = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082F00AtanSeries.lo = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_562dc185cf77d8c4
  have hBridge52 : q11EdgeS001G025082F00AtanSeries.hi = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5fe173d401c1535
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanH0) - ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) / (13 : Rat))) = q11EdgeS001G025082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanH0) + ((q11EdgeS001G025082F00AtanDown * q11EdgeS001G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F00AtanUp - q11EdgeS001G025082F00AtanDown)) = q11EdgeS001G025082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e03e3e8e9a6de8d : q11EdgeS001G025082F00AtanShifted.lo = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f82d9e620fb201ac : q11EdgeS001G025082F00AtanShifted.hi = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanShifted_exact : atanS q11EdgeS001G025082F00AtanReduced = q11EdgeS001G025082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082F00AtanReduced q11EdgeS001G025082F00AtanRatio q11EdgeS001G025082F00AtanIndex q11EdgeS001G025082F00AtanSeries q11EdgeS001G025082F00AtanShifted
    q11EdgeS001G025082F00AtanIndex_exact q11EdgeS001G025082F00AtanRatio_exact q11EdgeS001G025082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00AtanSeries.lo = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_562dc185cf77d8c4
  have hBridge5 : q11EdgeS001G025082F00AtanSeries.hi = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5fe173d401c1535
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082F00AtanSeries.lo) = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082F00AtanSeries.hi) = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082F00AtanShifted.lo = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e03e3e8e9a6de8d
  have hBridge17 : q11EdgeS001G025082F00AtanShifted.hi = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f82d9e620fb201ac
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082F00AtanSeries.lo) = q11EdgeS001G025082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082F00AtanSeries.hi) = q11EdgeS001G025082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9986e6f307941613 : q11EdgeS001G025082F00AtanPositive.lo = N3.frac (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab1a4a9aff5cfb56 : q11EdgeS001G025082F00AtanPositive.hi = N3.frac (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F00AtanPositive_exact : atanP q11EdgeS001G025082F00AtanMagnitude = q11EdgeS001G025082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082F00AtanMagnitude q11EdgeS001G025082F00AtanReduced q11EdgeS001G025082F00AtanShifted q11EdgeS001G025082F00AtanPositive
    q11EdgeS001G025082F00AtanReduced_exact q11EdgeS001G025082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00AtanMagnitude = N3.frac (3634105410107048933829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (3634105410107048933829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3490178400582048933828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082F00AtanShifted.lo = N3.frac (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e03e3e8e9a6de8d
  have hBridge24 : q11EdgeS001G025082F00AtanShifted.hi = N3.frac (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f82d9e620fb201ac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (57468374090547021144456398300693058580813250855704967334416499351776511164835878191886569208396986918955954365935290035326516652606048949428143286470278671 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F00AtanShifted.hi) = N3.frac (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (57468374089226603687673557731416570116565997579697525454547061388173731046025895506396528663311386747468530731728323742834659853154321087644654259218448881 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F00AtanShifted.lo) = N3.frac (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082F00AtanPositive.lo = N3.frac (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9986e6f307941613
  have hBridge46 : q11EdgeS001G025082F00AtanPositive.hi = N3.frac (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab1a4a9aff5cfb56
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F00AtanShifted.hi) = q11EdgeS001G025082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F00AtanShifted.lo) = q11EdgeS001G025082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082F00AtanValue_exact : atanI q11EdgeS001G025082F00AtanArgument = q11EdgeS001G025082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082F00AtanArgument q11EdgeS001G025082F00AtanMagnitude q11EdgeS001G025082F00AtanPositive q11EdgeS001G025082F00AtanValue
    q11EdgeS001G025082F00AtanMagnitude_exact q11EdgeS001G025082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00AtanArgument = N3.frac (3634105410107048933829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (3634105410107048933829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634105410107048933829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F00AtanPositive.lo = N3.frac (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9986e6f307941613
  have hBridge10 : q11EdgeS001G025082F00AtanPositive.hi = N3.frac (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab1a4a9aff5cfb56
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1683585939133 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23770291347479691607836238392594957824157780805484486393907543384493727091130094062545981311737833279457091579233525259375948653003365801494906567249217364784712559624192 rfl
  have hInt13 : (42401047558787895782892471703395403734822055729658715789133140690976444115585256281404480880365657776988864209864826481725030575245458816790253515109302089075911151089517 : Int) * 1099511627776 < ((1683585939133 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3920866993243285881411081674562344574354584159210873702673522510167170380896754894169181944876565901519037230585800048355833070462193004486009809941182635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS001G025082F00AtanPositive.lo) = N3.frac (1683585939133) 1099511627776 := root129_rdn_cert (1683585939133 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1683585939135 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23770294262260943685038582722606844568929979359475639155759393565790379378409945832930804375345251183033456722909547659899546325318700006187999960827259016168480067026943 rfl
  have hInt17 : (42401047558813080747340292587744215316914121593224014360907147789458726384032524378774247627878334139301115556280325050286387369796793294696547941366778614146770322819219 : Int) * 1099511627776 ≤ (1683585939135 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3920864078462033804208737344550457829582385605219720940821672328870518093616903123784358881269147997942672086909777647832235398146858799792916416363140983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS001G025082F00AtanPositive.hi) = N3.frac (1683585939135) 1099511627776 := root129_rup_cert (1683585939135 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082F00AtanValue.lo = N3.frac (1683585939133) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082F00AtanValue.hi = N3.frac (1683585939135) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683585939133 : Int) * 1099511627776 = (1683585939133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082F00AtanPositive.lo) = q11EdgeS001G025082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683585939135 : Int) * 1099511627776 = (1683585939135 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082F00AtanPositive.hi) = q11EdgeS001G025082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082F00 : EV := ⟨⟨((402141174149 : Rat) / 1099511627776), ((402141174153 : Rat) / 1099511627776)⟩, ⟨((2343011259851 : Rat) / 2199023255552), ((2343011259853 : Rat) / 2199023255552)⟩, ⟨((1683585939133 : Rat) / 1099511627776), ((1683585939135 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082F00AtU_exact : edge q11EdgeS001G025082F00U q11EdgeS001G025082Y = q11EdgeS001G025082F00 := by
  refine q11Edge082_exact q11EdgeS001G025082F00U q11EdgeS001G025082Y q11EdgeS001G025082F00LogArgument q11EdgeS001G025082F00AtanArgument q11EdgeS001G025082F00LogValue q11EdgeS001G025082F00AtanValue q11EdgeS001G025082F00
    q11EdgeS001G025082F00LogArgument_exact q11EdgeS001G025082F00AtanArgument_exact q11EdgeS001G025082F00LogValue_exact q11EdgeS001G025082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F00U = N3.frac (3634105410107048933829) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (3634105410107048933829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634105410107048933829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082F00LogValue.lo = N3.frac (2343011259851) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082F00LogValue.hi = N3.frac (2343011259853) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2343011259851 : Int) * (2199023255552 : Int) = (2343011259851 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) = N3.frac (2343011259851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2343011259853 : Int) * (2199023255552 : Int) = (2343011259853 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) = N3.frac (2343011259853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082F00AtanValue.lo = N3.frac (1683585939133) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082F00AtanValue.hi = N3.frac (1683585939135) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2343011259851 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143988004299 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) - (1 : Rat)) = N3.frac (143988004299) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634105410107048933829 : Int) * (143988004299 : Int) * (2755728247634176190085815336960000 : Int) = (523267585413512919934373418530871 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) - (1 : Rat))) = N3.frac (523267585413512919934373418530871) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1683585939133 : Int) * (4305825386928400297009086464 : Int) = (757229654680473003880703125 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.lo) = N3.frac (757229654680473003880703125) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((523267585413512919934373418530871 : Int) * 4305825386928400297009086464 + (757229654680473003880703125 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (1007894564409015642418023418530871 : Int) * 2755728247634176190085815336960000 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.lo)) = N3.frac (1007894564409015642418023418530871) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2343011259853 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143988004301 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) - (1 : Rat)) = N3.frac (143988004301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3634105410107048933829 : Int) * (143988004301 : Int) * (2755728247634176190085815336960000 : Int) = (523267585420781130754587516398529 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) - (1 : Rat))) = N3.frac (523267585420781130754587516398529) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1683585939135 : Int) * (4305825386928400297009086464 : Int) = (757229654681372547690234375 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.hi) = N3.frac (757229654681372547690234375) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((523267585420781130754587516398529 : Int) * 4305825386928400297009086464 + (757229654681372547690234375 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (1007894564416859561276337516398529 : Int) * 2755728247634176190085815336960000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.hi)) = N3.frac (1007894564416859561276337516398529) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (402141174149 : Int) * 2755728247634176190085815336960000 ≤ (1007894564409015642418023418530871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 765419943438088874279619470032896 rfl
  have hInt80 : (1007894564409015642418023418530871 : Int) * 1099511627776 < ((402141174149 : Int)+1) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990308304196087315806195866927103 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.lo))) = N3.frac (402141174149) 1099511627776 := root129_rdn_cert (402141174149 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((402141174153 : Int)-1) * 2755728247634176190085815336960000 < (1007894564416859561276337516398529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122715192583357561579791664021503 rfl
  have hInt84 : (1007894564416859561276337516398529 : Int) * 1099511627776 ≤ (402141174153 : Int) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633013055050818628506023672938496 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.hi))) = N3.frac (402141174153) 1099511627776 := root129_rup_cert (402141174153 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082F00.g.lo = N3.frac (402141174149) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (402141174149 : Int) * 1099511627776 = (402141174149 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.lo))) = q11EdgeS001G025082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082F00.g.hi = N3.frac (402141174153) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402141174153 : Int) * 1099511627776 = (402141174153 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F00AtanValue.hi))) = q11EdgeS001G025082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082F00.l.lo = N3.frac (2343011259851) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2343011259851 : Int) * 2199023255552 = (2343011259851 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.lo) = q11EdgeS001G025082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082F00.l.hi = N3.frac (2343011259853) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2343011259853 : Int) * 2199023255552 = (2343011259853 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F00LogValue.hi) = q11EdgeS001G025082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082F00.a.lo = N3.frac (1683585939133) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1683585939133 : Int) * 1099511627776 = (1683585939133 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082F00AtanValue.lo = q11EdgeS001G025082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082F00.a.hi = N3.frac (1683585939135) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1683585939135 : Int) * 1099511627776 = (1683585939135 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082F00AtanValue.hi = q11EdgeS001G025082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082F00_exact : edge (q11EdgeS001G025082X + frequencyEdge 0) q11EdgeS001G025082Y = q11EdgeS001G025082F00 := by
  rw [q11EdgeS001G025082F00U_exact]
  exact q11EdgeS001G025082F00AtU_exact

end Li2Lean.P0.Q11Data
end
