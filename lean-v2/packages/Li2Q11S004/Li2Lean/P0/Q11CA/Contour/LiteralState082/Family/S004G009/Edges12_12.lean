/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G009.Coordinates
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
def q11EdgeS004G009082F03U : Rat := ((487146119076988002669 : Rat) / 85799672839270405000)
def q11EdgeS004G009082F03LogArgument : Rat := ((240455618818991125273933698276961951123561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082F03AtanArgument : Rat := ((487146119076988002669 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082F03U_exact : q11EdgeS004G009082X + frequencyEdge 3 = q11EdgeS004G009082F03U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 2 + (7 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (487146119076988002669 : Int) * 85799672839270405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G009082X + frequencyEdge 3) = N3.frac (487146119076988002669) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082F03U = N3.frac (487146119076988002669) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (487146119076988002669 : Int) * 85799672839270405000 = (487146119076988002669 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X + frequencyEdge 3) = q11EdgeS004G009082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082F03LogArgument_exact : q11EdgeS004G009082F03U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082F03LogArgument := by
  have hBridge1 : q11EdgeS004G009082F03U = N3.frac (487146119076988002669) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487146119076988002669 : Int) * (487146119076988002669 : Int) * (7361583859325835640989132708864025000000 : Int) = (237311341331770974425457135776961951123561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082F03U * q11EdgeS004G009082F03U) = N3.frac (237311341331770974425457135776961951123561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03U ^ 2) = (q11EdgeS004G009082F03U * q11EdgeS004G009082F03U) := pow_two q11EdgeS004G009082F03U
  have hBridge8 : (q11EdgeS004G009082F03U ^ 2) = N3.frac (237311341331770974425457135776961951123561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((237311341331770974425457135776961951123561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (240455618818991125273933698276961951123561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082F03U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (240455618818991125273933698276961951123561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082F03LogArgument = N3.frac (240455618818991125273933698276961951123561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240455618818991125273933698276961951123561 : Int) * 7361583859325835640989132708864025000000 = (240455618818991125273933698276961951123561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082F03U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082F03AtanArgument_exact : q11EdgeS004G009082F03U / q11EdgeS004G009082Y = q11EdgeS004G009082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G009082F03U = N3.frac (487146119076988002669) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (487146119076988002669 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (487146119076988002669 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082F03U / q11EdgeS004G009082Y) = N3.frac (487146119076988002669) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082F03AtanArgument = N3.frac (487146119076988002669) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (487146119076988002669 : Int) * 56073857431250000000 = (487146119076988002669 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082F03U / q11EdgeS004G009082Y) = q11EdgeS004G009082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082F03LogK : Int := 5
def q11EdgeS004G009082F03LogDown : Rat := ((1122311761927 : Rat) / 1099511627776)
def q11EdgeS004G009082F03LogUp : Rat := ((140288970241 : Rat) / 137438953472)
def q11EdgeS004G009082F03LogY : Rat := ((22800134151 : Rat) / 2221823389703)
theorem q11EdgeS004G009082F03LogK_exact : logRed q11EdgeS004G009082F03LogArgument = q11EdgeS004G009082F03LogK := by
  have hBridge1 : q11EdgeS004G009082F03LogArgument = N3.frac (240455618818991125273933698276961951123561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (135589190627449745258004285771607294041 : Int) * 240455618818991125273933698276961951123561 + (-4428827187261755584861758939488868690674 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082F03LogArgument.num = (240455618818991125273933698276961951123561 : Int) ∧ q11EdgeS004G009082F03LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (135589190627449745258004285771607294041) (-4428827187261755584861758939488868690674) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 240455618818991125273933698276961951123561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (240455618818991125273933698276961951123561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 240455618818991125273933698276961951123561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235570683498426740511652246683648800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240455618818991125273933698276961951123561 : Int) * 1 * (235570683498426740511652246683648800000000 : Int) = (240455618818991125273933698276961951123561 : Int) * 7361583859325835640989132708864025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082F03LogArgument / pow2z (5 : Int)) = N3.frac (240455618818991125273933698276961951123561) (235570683498426740511652246683648800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (235570683498426740511652246683648800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235570683498426740511652246683648799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (240455618818991125273933698276961951123561 : Int) * 3 ≤ (4 : Int) * 235570683498426740511652246683648800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220915877536733586224807891903709346629317 rfl
  have hBridge42 : (q11EdgeS004G009082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (235570683498426740511652246683648800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235570683498426740511652246683648799999999 rfl
  have hInt45 : (2 : Int) * 235570683498426740511652246683648800000000 ≤ (240455618818991125273933698276961951123561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250225489460119894798496601463588253370683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G009082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 240455618818991125273933698276961951123561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G009082F03LogDown_exact : rdn (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK) = q11EdgeS004G009082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogArgument = N3.frac (240455618818991125273933698276961951123561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235570683498426740511652246683648800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240455618818991125273933698276961951123561 : Int) * 1 * (235570683498426740511652246683648800000000 : Int) = (240455618818991125273933698276961951123561 : Int) * 7361583859325835640989132708864025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK) = N3.frac (240455618818991125273933698276961951123561) (235570683498426740511652246683648800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (235570683498426740511652246683648800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122311761927 : Int) * 235570683498426740511652246683648800000000 ≤ (240455618818991125273933698276961951123561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87331375876712045768154050604269615630336 rfl
  have hInt18 : (240455618818991125273933698276961951123561 : Int) * 1099511627776 < ((1122311761927 : Int)+1) * 235570683498426740511652246683648800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148239307621714694743498196079379184369663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK)) = N3.frac (1122311761927) 1099511627776 := root129_rdn_cert (1122311761927 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F03LogDown = N3.frac (1122311761927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122311761927 : Int) * 1099511627776 = (1122311761927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK)) = q11EdgeS004G009082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F03LogUp_exact : rup (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK) = q11EdgeS004G009082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G009082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogArgument = N3.frac (240455618818991125273933698276961951123561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235570683498426740511652246683648800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240455618818991125273933698276961951123561 : Int) * 1 * (235570683498426740511652246683648800000000 : Int) = (240455618818991125273933698276961951123561 : Int) * 7361583859325835640989132708864025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK) = N3.frac (240455618818991125273933698276961951123561) (235570683498426740511652246683648800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (235570683498426740511652246683648800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122311761928 : Int)-1) * 235570683498426740511652246683648800000000 < (240455618818991125273933698276961951123561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87331375876712045768154050604269615630335 rfl
  have hInt18 : (240455618818991125273933698276961951123561 : Int) * 1099511627776 ≤ (1122311761928 : Int) * 235570683498426740511652246683648800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148239307621714694743498196079379184369664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK)) = N3.frac (1122311761928) 1099511627776 := root129_rup_cert (1122311761928 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F03LogUp = N3.frac (140288970241) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122311761928 : Int) * 137438953472 = (140288970241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082F03LogArgument / pow2z q11EdgeS004G009082F03LogK)) = q11EdgeS004G009082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F03LogY_exact : logCoordinate q11EdgeS004G009082F03LogDown = q11EdgeS004G009082F03LogY := by
  have hBridge1 : q11EdgeS004G009082F03LogDown = N3.frac (1122311761927) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1122311761927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (22800134151 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082F03LogDown - (1 : Rat)) = N3.frac (22800134151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1122311761927 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2221823389703 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082F03LogDown + (1 : Rat)) = N3.frac (2221823389703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22800134151 : Int) * 1099511627776 * (2221823389703 : Int) = (22800134151 : Int) * 1099511627776 * (2221823389703 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082F03LogDown - (1 : Rat)) / (q11EdgeS004G009082F03LogDown + (1 : Rat))) = N3.frac (22800134151) (2221823389703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082F03LogDown = ((q11EdgeS004G009082F03LogDown - (1 : Rat)) / (q11EdgeS004G009082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082F03LogDown = N3.frac (22800134151) (2221823389703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt23 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22800134151 : Int) * 2221823389703 = (22800134151 : Int) * 2221823389703 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082F03LogDown = q11EdgeS004G009082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082F03LogH0 : Rat := ((1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868 : Rat) / 1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865)
def q11EdgeS004G009082F03LogH1 : Rat := ((228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809 : Rat) / 685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955)
def q11EdgeS004G009082F03LogH2 : Rat := ((9263617194025592324156558647562716068386083105689339823522795590640284826208 : Rat) / 46314601945562193667991340660317830587359209879510188768060471994842790331665)
def q11EdgeS004G009082F03LogH3 : Rat := ((268081222484786961026929515093662286229633460021975 : Rat) / 1876414856091544372740584783496617514584978062971437)
def q11EdgeS004G009082F03LogH4 : Rat := ((54306169540400351439127508 : Rat) / 488713418328101571636392691)
def q11EdgeS004G009082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F03LogP1 : Rat := ((519846117303596490801 : Rat) / 4936499175031329006428209)
def q11EdgeS004G009082F03LogP2 : Rat := ((270239985675624602847622968660681677621601 : Rat) / 24369024105084991853773828357098928760843870947681)
def q11EdgeS004G009082F03LogP3 : Rat := ((140483207293652982665236079446625705694344031403752635555392401 : Rat) / 120297667391070632903873612104721637889244700985740750046910316869721533329)
def q11EdgeS004G009082F03LogP4 : Rat := ((73029649857961790534813780646044439713800339816689917869785520208429111596141803201 : Rat) / 593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761)
def q11EdgeS004G009082F03LogP5 : Rat := ((37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001 : Rat) / 2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049)
def q11EdgeS004G009082F03LogP6 : Rat := ((19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801 : Rat) / 14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241)
theorem q11EdgeS004G009082F03LogH6_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 6 0 = q11EdgeS004G009082F03LogH6 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082F03LogH5_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 5 1 = q11EdgeS004G009082F03LogH5 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519846117303596490801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4936499175031329006428209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH6)) = q11EdgeS004G009082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 5 0 q11EdgeS004G009082F03LogH6 q11EdgeS004G009082F03LogH5 q11EdgeS004G009082F03LogH6_exact hBridge32
theorem q11EdgeS004G009082F03LogH4_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 4 2 = q11EdgeS004G009082F03LogH4 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH4 = N3.frac (54306169540400351439127508) (488713418328101571636392691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54301490925344619070710299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519846117303596490801 : Int) * (1 : Int) * (54301490925344619070710299 : Int) = (519846117303596490801 : Int) * 4936499175031329006428209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH5) = N3.frac (519846117303596490801) (54301490925344619070710299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54301490925344619070710299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488713418328101571636392691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54301490925344619070710299 + (519846117303596490801 : Int) * 9) * (488713418328101571636392691 : Int) = (54306169540400351439127508 : Int) * 9 * 54301490925344619070710299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH5)) = N3.frac (54306169540400351439127508) (488713418328101571636392691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488713418328101571636392691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488713418328101571636392691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54306169540400351439127508 : Int) * 488713418328101571636392691 = (54306169540400351439127508 : Int) * 488713418328101571636392691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH5)) = q11EdgeS004G009082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 4 1 q11EdgeS004G009082F03LogH5 q11EdgeS004G009082F03LogH4 q11EdgeS004G009082F03LogH5_exact hBridge32
theorem q11EdgeS004G009082F03LogH3_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 3 3 = q11EdgeS004G009082F03LogH3 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH3 = N3.frac (268081222484786961026929515093662286229633460021975) (1876414856091544372740584783496617514584978062971437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F03LogH4 = N3.frac (54306169540400351439127508) (488713418328101571636392691) := rfl
  have hInt19 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488713418328101571636392691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268059265155934910391512111928088216369282580424491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519846117303596490801 : Int) * (54306169540400351439127508 : Int) * (268059265155934910391512111928088216369282580424491 : Int) = (3136761264578662202486166510581408621554228212 : Int) * 4936499175031329006428209 * 488713418328101571636392691 := rfl
  have hBridge23 : ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH4) = N3.frac (3136761264578662202486166510581408621554228212) (268059265155934910391512111928088216369282580424491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268059265155934910391512111928088216369282580424491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1876414856091544372740584783496617514584978062971437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268059265155934910391512111928088216369282580424491 + (3136761264578662202486166510581408621554228212 : Int) * 7) * (1876414856091544372740584783496617514584978062971437 : Int) = (268081222484786961026929515093662286229633460021975 : Int) * 7 * 268059265155934910391512111928088216369282580424491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH4)) = N3.frac (268081222484786961026929515093662286229633460021975) (1876414856091544372740584783496617514584978062971437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1876414856091544372740584783496617514584978062971437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1876414856091544372740584783496617514584978062971437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268081222484786961026929515093662286229633460021975 : Int) * 1876414856091544372740584783496617514584978062971437 = (268081222484786961026929515093662286229633460021975 : Int) * 1876414856091544372740584783496617514584978062971437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH4)) = q11EdgeS004G009082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 3 2 q11EdgeS004G009082F03LogH4 q11EdgeS004G009082F03LogH3 q11EdgeS004G009082F03LogH4_exact hBridge32
theorem q11EdgeS004G009082F03LogH2_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 2 4 = q11EdgeS004G009082F03LogH2 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH2 = N3.frac (9263617194025592324156558647562716068386083105689339823522795590640284826208) (46314601945562193667991340660317830587359209879510188768060471994842790331665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F03LogH3 = N3.frac (268081222484786961026929515093662286229633460021975) (1876414856091544372740584783496617514584978062971437) := rfl
  have hInt19 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1876414856091544372740584783496617514584978062971437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9262920389112438733598268132063566117471841975902037753612094398968558066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519846117303596490801 : Int) * (268081222484786961026929515093662286229633460021975 : Int) * (9262920389112438733598268132063566117471841975902037753612094398968558066333 : Int) = (139360982630718111658103099829990182848225957460413982140238334345351975 : Int) * 4936499175031329006428209 * 1876414856091544372740584783496617514584978062971437 := rfl
  have hBridge23 : ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH3) = N3.frac (139360982630718111658103099829990182848225957460413982140238334345351975) (9262920389112438733598268132063566117471841975902037753612094398968558066333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9262920389112438733598268132063566117471841975902037753612094398968558066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46314601945562193667991340660317830587359209879510188768060471994842790331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9262920389112438733598268132063566117471841975902037753612094398968558066333 + (139360982630718111658103099829990182848225957460413982140238334345351975 : Int) * 5) * (46314601945562193667991340660317830587359209879510188768060471994842790331665 : Int) = (9263617194025592324156558647562716068386083105689339823522795590640284826208 : Int) * 5 * 9262920389112438733598268132063566117471841975902037753612094398968558066333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH3)) = N3.frac (9263617194025592324156558647562716068386083105689339823522795590640284826208) (46314601945562193667991340660317830587359209879510188768060471994842790331665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46314601945562193667991340660317830587359209879510188768060471994842790331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46314601945562193667991340660317830587359209879510188768060471994842790331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9263617194025592324156558647562716068386083105689339823522795590640284826208 : Int) * 46314601945562193667991340660317830587359209879510188768060471994842790331665 = (9263617194025592324156558647562716068386083105689339823522795590640284826208 : Int) * 46314601945562193667991340660317830587359209879510188768060471994842790331665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH3)) = q11EdgeS004G009082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 2 3 q11EdgeS004G009082F03LogH3 q11EdgeS004G009082F03LogH2 q11EdgeS004G009082F03LogH3_exact hBridge32
theorem q11EdgeS004G009082F03LogH1_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 1 5 = q11EdgeS004G009082F03LogH1 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH1 = N3.frac (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809) (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F03LogH2 = N3.frac (9263617194025592324156558647562716068386083105689339823522795590640284826208) (46314601945562193667991340660317830587359209879510188768060471994842790331665) := rfl
  have hInt19 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46314601945562193667991340660317830587359209879510188768060471994842790331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228631994296172154415301936100107830040160550268046294386077720236922916284633917276172111180121937985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519846117303596490801 : Int) * (9263617194025592324156558647562716068386083105689339823522795590640284826208 : Int) * (228631994296172154415301936100107830040160550268046294386077720236922916284633917276172111180121937985 : Int) = (4815655430501041440567768485217622329652602889258254282064625717274974985625875228275876955712608 : Int) * 4936499175031329006428209 * 46314601945562193667991340660317830587359209879510188768060471994842790331665 := rfl
  have hBridge23 : ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH2) = N3.frac (4815655430501041440567768485217622329652602889258254282064625717274974985625875228275876955712608) (228631994296172154415301936100107830040160550268046294386077720236922916284633917276172111180121937985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228631994296172154415301936100107830040160550268046294386077720236922916284633917276172111180121937985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228631994296172154415301936100107830040160550268046294386077720236922916284633917276172111180121937985 + (4815655430501041440567768485217622329652602889258254282064625717274974985625875228275876955712608 : Int) * 3) * (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 : Int) = (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809 : Int) * 3 * 228631994296172154415301936100107830040160550268046294386077720236922916284633917276172111180121937985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH2)) = N3.frac (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809) (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809 : Int) * 685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 = (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809 : Int) * 685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH2)) = q11EdgeS004G009082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 1 4 q11EdgeS004G009082F03LogH2 q11EdgeS004G009082F03LogH1 q11EdgeS004G009082F03LogH2_exact hBridge32
theorem q11EdgeS004G009082F03LogH0_exact : hsum (q11EdgeS004G009082F03LogY ^ 2) 0 6 = q11EdgeS004G009082F03LogH0 := by
  have hBridge1 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt2 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge6 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge8 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F03LogH0 = N3.frac (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868) (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F03LogH1 = N3.frac (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809) (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955) := rfl
  have hInt19 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (519846117303596490801 : Int) * (228646441262463657539623639405563482907149508076714069148923914114074741209590794901856938810989075809 : Int) * (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) = (39620321575192189142337352406405175773356946119593961110760463192440602085322754707645904369265051936758582828186186711003 : Int) * 4936499175031329006428209 * 685895982888516463245905808300323490120481650804138883158233160710768748853901751828516333540365813955 := rfl
  have hBridge23 : ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH1) = N3.frac (39620321575192189142337352406405175773356946119593961110760463192440602085322754707645904369265051936758582828186186711003) (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 + (39620321575192189142337352406405175773356946119593961110760463192440602085322754707645904369265051936758582828186186711003 : Int) * 1) * (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) = (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868 : Int) * 1 * 1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH1)) = N3.frac (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868) (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868 : Int) * 1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 = (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868 : Int) * 1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F03LogY ^ 2) * q11EdgeS004G009082F03LogH1)) = q11EdgeS004G009082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 0 5 q11EdgeS004G009082F03LogH1 q11EdgeS004G009082F03LogH0 q11EdgeS004G009082F03LogH1_exact hBridge32
theorem q11EdgeS004G009082F03LogP0_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F03LogP0 := by
  have hBridge1 : q11EdgeS004G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082F03LogP1_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F03LogP1 := by
  have hBridge1 : q11EdgeS004G009082F03LogP1 = N3.frac (519846117303596490801) (4936499175031329006428209) := rfl
  have hBridge2 : q11EdgeS004G009082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt4 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge8 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge10 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (519846117303596490801 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 1 * 4936499175031329006428209 := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogP0 * (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (519846117303596490801 : Int) * 4936499175031329006428209 = (519846117303596490801 : Int) * 4936499175031329006428209 := rfl
  have hBridge19 : (q11EdgeS004G009082F03LogP0 * (q11EdgeS004G009082F03LogY ^ 2)) = q11EdgeS004G009082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 0 q11EdgeS004G009082F03LogP0 q11EdgeS004G009082F03LogP1 q11EdgeS004G009082F03LogP0_exact hBridge19
theorem q11EdgeS004G009082F03LogP2_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F03LogP2 := by
  have hBridge1 : q11EdgeS004G009082F03LogP2 = N3.frac (270239985675624602847622968660681677621601) (24369024105084991853773828357098928760843870947681) := rfl
  have hBridge2 : q11EdgeS004G009082F03LogP1 = N3.frac (519846117303596490801) (4936499175031329006428209) := rfl
  have hBridge3 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt4 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge8 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge10 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge9.trans hBridge8
  have hInt11 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24369024105084991853773828357098928760843870947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519846117303596490801 : Int) * (519846117303596490801 : Int) * (24369024105084991853773828357098928760843870947681 : Int) = (270239985675624602847622968660681677621601 : Int) * 4936499175031329006428209 * 4936499175031329006428209 := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogP1 * (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (270239985675624602847622968660681677621601) (24369024105084991853773828357098928760843870947681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24369024105084991853773828357098928760843870947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24369024105084991853773828357098928760843870947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270239985675624602847622968660681677621601 : Int) * 24369024105084991853773828357098928760843870947681 = (270239985675624602847622968660681677621601 : Int) * 24369024105084991853773828357098928760843870947681 := rfl
  have hBridge19 : (q11EdgeS004G009082F03LogP1 * (q11EdgeS004G009082F03LogY ^ 2)) = q11EdgeS004G009082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 1 q11EdgeS004G009082F03LogP1 q11EdgeS004G009082F03LogP2 q11EdgeS004G009082F03LogP1_exact hBridge19
theorem q11EdgeS004G009082F03LogP3_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F03LogP3 := by
  have hBridge1 : q11EdgeS004G009082F03LogP3 = N3.frac (140483207293652982665236079446625705694344031403752635555392401) (120297667391070632903873612104721637889244700985740750046910316869721533329) := rfl
  have hBridge2 : q11EdgeS004G009082F03LogP2 = N3.frac (270239985675624602847622968660681677621601) (24369024105084991853773828357098928760843870947681) := rfl
  have hBridge3 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt4 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge8 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge10 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge9.trans hBridge8
  have hInt11 : (24369024105084991853773828357098928760843870947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120297667391070632903873612104721637889244700985740750046910316869721533329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270239985675624602847622968660681677621601 : Int) * (519846117303596490801 : Int) * (120297667391070632903873612104721637889244700985740750046910316869721533329 : Int) = (140483207293652982665236079446625705694344031403752635555392401 : Int) * 24369024105084991853773828357098928760843870947681 * 4936499175031329006428209 := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogP2 * (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (140483207293652982665236079446625705694344031403752635555392401) (120297667391070632903873612104721637889244700985740750046910316869721533329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120297667391070632903873612104721637889244700985740750046910316869721533329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120297667391070632903873612104721637889244700985740750046910316869721533329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140483207293652982665236079446625705694344031403752635555392401 : Int) * 120297667391070632903873612104721637889244700985740750046910316869721533329 = (140483207293652982665236079446625705694344031403752635555392401 : Int) * 120297667391070632903873612104721637889244700985740750046910316869721533329 := rfl
  have hBridge19 : (q11EdgeS004G009082F03LogP2 * (q11EdgeS004G009082F03LogY ^ 2)) = q11EdgeS004G009082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 2 q11EdgeS004G009082F03LogP2 q11EdgeS004G009082F03LogP3 q11EdgeS004G009082F03LogP2_exact hBridge19
theorem q11EdgeS004G009082F03LogP4_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F03LogP4 := by
  have hBridge1 : q11EdgeS004G009082F03LogP4 = N3.frac (73029649857961790534813780646044439713800339816689917869785520208429111596141803201) (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761) := rfl
  have hBridge2 : q11EdgeS004G009082F03LogP3 = N3.frac (140483207293652982665236079446625705694344031403752635555392401) (120297667391070632903873612104721637889244700985740750046910316869721533329) := rfl
  have hBridge3 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt4 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge8 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge10 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge9.trans hBridge8
  have hInt11 : (120297667391070632903873612104721637889244700985740750046910316869721533329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140483207293652982665236079446625705694344031403752635555392401 : Int) * (519846117303596490801 : Int) * (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 : Int) = (73029649857961790534813780646044439713800339816689917869785520208429111596141803201 : Int) * 120297667391070632903873612104721637889244700985740750046910316869721533329 * 4936499175031329006428209 := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogP3 * (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (73029649857961790534813780646044439713800339816689917869785520208429111596141803201) (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73029649857961790534813780646044439713800339816689917869785520208429111596141803201 : Int) * 593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 = (73029649857961790534813780646044439713800339816689917869785520208429111596141803201 : Int) * 593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 := rfl
  have hBridge19 : (q11EdgeS004G009082F03LogP3 * (q11EdgeS004G009082F03LogY ^ 2)) = q11EdgeS004G009082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 3 q11EdgeS004G009082F03LogP3 q11EdgeS004G009082F03LogP4 q11EdgeS004G009082F03LogP3_exact hBridge19
theorem q11EdgeS004G009082F03LogP5_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F03LogP5 := by
  have hBridge1 : q11EdgeS004G009082F03LogP5 = N3.frac (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001) (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049) := rfl
  have hBridge2 : q11EdgeS004G009082F03LogP4 = N3.frac (73029649857961790534813780646044439713800339816689917869785520208429111596141803201) (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761) := rfl
  have hBridge3 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt4 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge8 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge10 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge9.trans hBridge8
  have hInt11 : (593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73029649857961790534813780646044439713800339816689917869785520208429111596141803201 : Int) * (519846117303596490801 : Int) * (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 : Int) = (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001 : Int) * 593849335834213388091693340519760597506910520176743621782020052563436146193854330587460029039277761 * 4936499175031329006428209 := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogP4 * (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001) (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001 : Int) * 2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 = (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001 : Int) * 2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 := rfl
  have hBridge19 : (q11EdgeS004G009082F03LogP4 * (q11EdgeS004G009082F03LogY ^ 2)) = q11EdgeS004G009082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 4 q11EdgeS004G009082F03LogP4 q11EdgeS004G009082F03LogP5 q11EdgeS004G009082F03LogP4_exact hBridge19
theorem q11EdgeS004G009082F03LogP6_exact : (q11EdgeS004G009082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F03LogP6 := by
  have hBridge1 : q11EdgeS004G009082F03LogP6 = N3.frac (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801) (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241) := rfl
  have hBridge2 : q11EdgeS004G009082F03LogP5 = N3.frac (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001) (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049) := rfl
  have hBridge3 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hInt4 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge8 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge10 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge9.trans hBridge8
  have hInt11 : (2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37964179926702583765193244883648034220814560545594729537565288980000689534815336956776687899603948854001 : Int) * (519846117303596490801 : Int) * (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 : Int) = (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801 : Int) * 2931536756438497036748336716317829930707030376179799493539370988234493017309678524108034266909495397593404553784915656760049 * 4936499175031329006428209 := rfl
  have hBridge15 : (q11EdgeS004G009082F03LogP5 * (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801) (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801 : Int) * 14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 = (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801 : Int) * 14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 := rfl
  have hBridge19 : (q11EdgeS004G009082F03LogP5 * (q11EdgeS004G009082F03LogY ^ 2)) = q11EdgeS004G009082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03LogY ^ 2) 5 q11EdgeS004G009082F03LogP5 q11EdgeS004G009082F03LogP6 q11EdgeS004G009082F03LogP5_exact hBridge19
def q11EdgeS004G009082F03LogPositive : QI := ⟨((3833183877507 : Rat) / 1099511627776), ((3833183877509 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082F03LogPositive_exact : logPos q11EdgeS004G009082F03LogArgument q11EdgeS004G009082F03LogK = q11EdgeS004G009082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082F03LogArgument q11EdgeS004G009082F03LogK q11EdgeS004G009082F03LogDown q11EdgeS004G009082F03LogUp q11EdgeS004G009082F03LogY q11EdgeS004G009082F03LogH0 q11EdgeS004G009082F03LogP6 q11EdgeS004G009082F03LogPositive
    q11EdgeS004G009082F03LogDown_exact q11EdgeS004G009082F03LogUp_exact q11EdgeS004G009082F03LogY_exact q11EdgeS004G009082F03LogH0_exact q11EdgeS004G009082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03LogDown = N3.frac (1122311761927) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082F03LogUp = N3.frac (140288970241) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G009082F03LogY = N3.frac (22800134151) (2221823389703) := rfl
  have hBridge7 : q11EdgeS004G009082F03LogH0 = N3.frac (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868) (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865) := rfl
  have hBridge8 : q11EdgeS004G009082F03LogP6 = N3.frac (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801) (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1122311761927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122311761926 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2221823389703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2221823389702 rfl
  have hInt15 : (0 : Int) * 2221823389703 ≤ (22800134151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22800134151 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G009082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22800134151 : Int) * (1128681271550396551337251973134770928497980051775342398973768590933472252266311554536300838664524993125397511790020714039329868 : Int) * (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) = (25734084405070301127737103431162225172408774112999732410560088603313409667908017221389011720844977527951416034014076423165530080541122068 : Int) * 2221823389703 * 1128641651228821359148109635782364523322206694829222805012657830470279811664226231781593192760155728073460753207192527852618865 := rfl
  have hBridge21 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0) = N3.frac (25734084405070301127737103431162225172408774112999732410560088603313409667908017221389011720844977527951416034014076423165530080541122068) (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25734084405070301127737103431162225172408774112999732410560088603313409667908017221389011720844977527951416034014076423165530080541122068 : Int) * (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) = (51468168810140602255474206862324450344817548225999464821120177206626819335816034442778023441689955055902832068028152846331060161082244136 : Int) * 1 * 2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) = N3.frac (51468168810140602255474206862324450344817548225999464821120177206626819335816034442778023441689955055902832068028152846331060161082244136) (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32153181127570134985713442401495652487617908583752262512001605401137006943496014316225233793861988979833032132931516281560592652040470889767692433607899243784423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22800134151 : Int) * (19735531531511474586087617933726970298679360613330082539176028957361772351749975242357179456361767712142378033913989088544801 : Int) * (32153181127570134985713442401495652487617908583752262512001605401137006943496014316225233793861988979833032132931516281560592652040470889767692433607899243784423 : Int) = (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * 2221823389703 * 14471528779732658694035101517958219729810072727475361627218168679203977162748113626421685812259465711212128993367703538574594177351389464146857822241 := rfl
  have hBridge31 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) = N3.frac (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951) (32153181127570134985713442401495652487617908583752262512001605401137006943496014316225233793861988979833032132931516281560592652040470889767692433607899243784423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2221823389703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22800134151 : Int) * (22800134151 : Int) * (4936499175031329006428209 : Int) = (519846117303596490801 : Int) * 2221823389703 * 2221823389703 := rfl
  have hBridge36 : (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) = N3.frac (519846117303596490801) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G009082F03LogY ^ 2) = (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogY) := pow_two q11EdgeS004G009082F03LogY
  have hBridge38 : (q11EdgeS004G009082F03LogY ^ 2) = N3.frac (519846117303596490801) (4936499175031329006428209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4936499175031329006428209 - (519846117303596490801 : Int) * 1) * (4936499175031329006428209 : Int) = (4935979328914025409937408 : Int) * 1 * 4936499175031329006428209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2)) = N3.frac (4935979328914025409937408) (4936499175031329006428209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32153181127570134985713442401495652487617908583752262512001605401137006943496014316225233793861988979833032132931516281560592652040470889767692433607899243784423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4936499175031329006428209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32149795184257783367415823623573503120152107973297481014850099409582950806383693263014599294899351110346195801195484419007452814461576368431214966392301474021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4935979328914025409937408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * 4936499175031329006428209 * (32149795184257783367415823623573503120152107973297481014850099409582950806383693263014599294899351110346195801195484419007452814461576368431214966392301474021376 : Int) = (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * 32153181127570134985713442401495652487617908583752262512001605401137006943496014316225233793861988979833032132931516281560592652040470889767692433607899243784423 * (4935979328914025409937408 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))) = N3.frac (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951) (32149795184257783367415823623573503120152107973297481014850099409582950806383693263014599294899351110346195801195484419007452814461576368431214966392301474021376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32149795184257783367415823623573503120152107973297481014850099409582950806383693263014599294899351110346195801195484419007452814461576368431214966392301474021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * (16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 : Int) = (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * 1 * 32149795184257783367415823623573503120152107973297481014850099409582950806383693263014599294899351110346195801195484419007452814461576368431214966392301474021376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2)))) = N3.frac (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951) (16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G009082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G009082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G009082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G009082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((140288970241 : Int) * 1099511627776 - (1122311761927 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G009082F03LogUp - q11EdgeS004G009082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122311761927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1122311761927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1122311761927 : Int) = (1 : Int) * 1099511627776 * (1122311761927 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G009082F03LogUp - q11EdgeS004G009082F03LogDown) / q11EdgeS004G009082F03LogDown) = N3.frac (1) (1122311761927) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((51468168810140602255474206862324450344817548225999464821120177206626819335816034442778023441689955055902832068028152846331060161082244136 : Int) * 16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 - (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * 2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095) * (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) = (127022908671955791800953496971320735508623905778766615028081929582420330740091923784866463591582535640766559223131487486519615542337599262914922032165651131923609 : Int) * 2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 * 16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) = N3.frac (127022908671955791800953496971320735508623905778766615028081929582420330740091923784866463591582535640766559223131487486519615542337599262914922032165651131923609) (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G009082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((127022908671955791800953496971320735508623905778766615028081929582420330740091923784866463591582535640766559223131487486519615542337599262914922032165651131923609 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880) * (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 : Int) = (411527491577852175047524017318082844197794573357753963189541381160916650601143263038776245113330969611933705878341240743781322425224195243931541466175044192504967746304033282421 : Int) * 6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogK : Rat) * L2.lo)) = N3.frac (411527491577852175047524017318082844197794573357753963189541381160916650601143263038776245113330969611933705878341240743781322425224195243931541466175044192504967746304033282421) (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((51468168810140602255474206862324450344817548225999464821120177206626819335816034442778023441689955055902832068028152846331060161082244136 : Int) * 16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 + (449972766459752104358624887129008350216681960118831520737116173231309068659022195136672429063029554224346570785394578814371680173598951 : Int) * 2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095) * (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) = (127022908671955791800953843450350909517744261919929704364511596427529622240362891364319851699565403087856814460901866019276368289197104016740609098359384803115879 : Int) * 2507642419293210967471900519398649885596117077559463895334253240716763009750699563959629936300159478426328488484940030913638886240024547095 * 16074897592128891683707911811786751560076053986648740507425049704791475403191846631507299647449675555173097900597742209503726407230788184215607483196150737010688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) = N3.frac (127022908671955791800953843450350909517744261919929704364511596427529622240362891364319851699565403087856814460901866019276368289197104016740609098359384803115879) (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122311761927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((127022908671955791800953843450350909517744261919929704364511596427529622240362891364319851699565403087856814460901866019276368289197104016740609098359384803115879 : Int) * 1122311761927 + (1 : Int) * 6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880) * (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) = (127022908677470155797588293646892519772992960720666710092616552805515355184982673879961084974613375358280749539007721201815084460100301721319051254396626047337319 : Int) * 6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 * 1122311761927 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogUp - q11EdgeS004G009082F03LogDown) / q11EdgeS004G009082F03LogDown)) = N3.frac (127022908677470155797588293646892519772992960720666710092616552805515355184982673879961084974613375358280749539007721201815084460100301721319051254396626047337319) (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G009082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((127022908677470155797588293646892519772992960720666710092616552805515355184982673879961084974613375358280749539007721201815084460100301721319051254396626047337319 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880) * (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 : Int) = (411527491577957353194412349199423250630051401383182536641874469599854674166849210357364849306716573411432564180213815724688832846527245403609024119910209639168419025088834578059 : Int) * 6188835572969623298227546047537899350629280784859765095358644136344718030228860953130310364268125088741642691730130750658934666783853450923008881030518033749114880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogUp - q11EdgeS004G009082F03LogDown) / q11EdgeS004G009082F03LogDown)) + ((q11EdgeS004G009082F03LogK : Rat) * L2.hi)) = N3.frac (411527491577957353194412349199423250630051401383182536641874469599854674166849210357364849306716573411432564180213815724688832846527245403609024119910209639168419025088834578059) (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3833183877507 : Int) * 118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 ≤ (411527491577852175047524017318082844197794573357753963189541381160916650601143263038776245113330969611933705878341240743781322425224195243931541466175044192504967746304033282421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37901964042566821216947229687041787703284706696874775495418472150253685651848528170871758534062039531766666024218667148404765592047168536346316633025659061925842148794036125696 rfl
  have hInt114 : (411527491577852175047524017318082844197794573357753963189541381160916650601143263038776245113330969611933705878341240743781322425224195243931541466175044192504967746304033282421 : Int) * 1099511627776 < ((3833183877507 : Int)+1) * 118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80140706645482939567727339395941216878725195968449723546303713677854492109779831683450872620344032870074358216849805726407068109732262824337293921297881315674157851205963874303 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogK : Rat) * L2.lo))) = N3.frac (3833183877507) 1099511627776 := root129_rdn_cert (3833183877507 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3833183877509 : Int)-1) * 118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 < (411527491577957353194412349199423250630051401383182536641874469599854674166849210357364849306716573411432564180213815724688832846527245403609024119910209639168419025088834578059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35503888846170076586179417696184438650741520627884290895809357831739334715678827869733853411255991675411747973379099304193159951033408958018632752303542267071489924445224566783 rfl
  have hInt118 : (411527491577957353194412349199423250630051401383182536641874469599854674166849210357364849306716573411432564180213815724688832846527245403609024119910209639168419025088834578059 : Int) * 1099511627776 ≤ (3833183877509 : Int) * 118042670688049760784674569082983004582009902665324499041722185828108177761628359854322631154406072401841024241068472874811833701779431360683610554323540377600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82538781841879684198495151386798565931268382037440208145912827996368843045949531984588777743150080726429276267689373570618673750746022402664977802019998110528510075554775433216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogUp - q11EdgeS004G009082F03LogDown) / q11EdgeS004G009082F03LogDown)) + ((q11EdgeS004G009082F03LogK : Rat) * L2.hi))) = N3.frac (3833183877509) 1099511627776 := root129_rup_cert (3833183877509 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G009082F03LogPositive.lo = N3.frac (3833183877507) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G009082F03LogPositive.hi = N3.frac (3833183877509) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3833183877507 : Int) * 1099511627776 = (3833183877507 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogK : Rat) * L2.lo))) = q11EdgeS004G009082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3833183877509 : Int) * 1099511627776 = (3833183877509 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082F03LogY * q11EdgeS004G009082F03LogP6) / ((1 : Rat) - (q11EdgeS004G009082F03LogY ^ 2))))) + ((q11EdgeS004G009082F03LogUp - q11EdgeS004G009082F03LogDown) / q11EdgeS004G009082F03LogDown)) + ((q11EdgeS004G009082F03LogK : Rat) * L2.hi))) = q11EdgeS004G009082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G009082F03LogValue : QI := ⟨((3833183877507 : Rat) / 1099511627776), ((3833183877509 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082F03LogValue_exact : logI q11EdgeS004G009082F03LogArgument = q11EdgeS004G009082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082F03LogArgument q11EdgeS004G009082F03LogK q11EdgeS004G009082F03LogPositive q11EdgeS004G009082F03LogValue q11EdgeS004G009082F03LogK_exact q11EdgeS004G009082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03LogArgument = N3.frac (240455618818991125273933698276961951123561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (240455618818991125273933698276961951123561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240455618818991125273933698276961951123560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F03LogPositive.lo = N3.frac (3833183877507) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082F03LogPositive.hi = N3.frac (3833183877509) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082F03LogValue.lo = N3.frac (3833183877507) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082F03LogValue.hi = N3.frac (3833183877509) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3833183877507 : Int) * 1099511627776 = (3833183877507 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082F03LogPositive.lo = q11EdgeS004G009082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3833183877509 : Int) * 1099511627776 = (3833183877509 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082F03LogPositive.hi = q11EdgeS004G009082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082F03AtanMagnitude : Rat := ((487146119076988002669 : Rat) / 56073857431250000000)
def q11EdgeS004G009082F03AtanReduced : Rat := ((56073857431250000000 : Rat) / 487146119076988002669)
def q11EdgeS004G009082F03AtanRatio : Rat := ((56073857431250000000 : Rat) / 487146119076988002669)
def q11EdgeS004G009082F03AtanDown : Rat := ((126561324919 : Rat) / 1099511627776)
def q11EdgeS004G009082F03AtanUp : Rat := ((15820165615 : Rat) / 137438953472)
def q11EdgeS004G009082F03AtanIndex : Nat := 0
theorem q11EdgeS004G009082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082F03AtanArgument = q11EdgeS004G009082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082F03AtanArgument = N3.frac (487146119076988002669) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (487146119076988002669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487146119076988002669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082F03AtanMagnitude = N3.frac (487146119076988002669) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (487146119076988002669 : Int) * 56073857431250000000 = (487146119076988002669 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082F03AtanArgument = q11EdgeS004G009082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082F03AtanMagnitude = q11EdgeS004G009082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G009082F03AtanMagnitude = N3.frac (487146119076988002669) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (487146119076988002669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431072261645738002668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (487146119076988002669 : Int) = (56073857431250000000 : Int) * 1 * (487146119076988002669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082F03AtanMagnitude) = N3.frac (56073857431250000000) (487146119076988002669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082F03AtanReduced = N3.frac (56073857431250000000) (487146119076988002669) := rfl
  have hInt14 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 487146119076988002669 = (56073857431250000000 : Int) * 487146119076988002669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082F03AtanMagnitude) = q11EdgeS004G009082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082F03AtanIndex_exact : atIdx q11EdgeS004G009082F03AtanReduced = q11EdgeS004G009082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G009082F03AtanReduced = N3.frac (56073857431250000000) (487146119076988002669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (487146119076988002669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487146119076988002668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (56073857431250000000 : Int) * 8 < (1 : Int) * 487146119076988002669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38555259626988002668 rfl
  have hBridge13 : q11EdgeS004G009082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G009082F03AtanIndex]
theorem q11EdgeS004G009082F03AtanRatio_exact : (q11EdgeS004G009082F03AtanReduced - (q11EdgeS004G009082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082F03AtanReduced * ((q11EdgeS004G009082F03AtanIndex : Rat) / 4)) = q11EdgeS004G009082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G009082F03AtanReduced = N3.frac (56073857431250000000) (487146119076988002669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G009082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G009082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G009082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 1 - (0 : Int) * 487146119076988002669) * (487146119076988002669 : Int) = (56073857431250000000 : Int) * 487146119076988002669 * 1 := rfl
  have hBridge16 : (q11EdgeS004G009082F03AtanReduced - ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (56073857431250000000) (487146119076988002669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 487146119076988002669 * 1 := rfl
  have hBridge22 : (q11EdgeS004G009082F03AtanReduced * ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082F03AtanReduced * ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (56073857431250000000 : Int) * 1 * (487146119076988002669 : Int) = (56073857431250000000 : Int) * 487146119076988002669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F03AtanReduced - ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F03AtanReduced * ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (56073857431250000000) (487146119076988002669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082F03AtanRatio = N3.frac (56073857431250000000) (487146119076988002669) := rfl
  have hInt35 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (487146119076988002669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (56073857431250000000 : Int) * 487146119076988002669 = (56073857431250000000 : Int) * 487146119076988002669 := rfl
  have hBridge38 : ((q11EdgeS004G009082F03AtanReduced - ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F03AtanReduced * ((q11EdgeS004G009082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082F03AtanDown_exact : rdn q11EdgeS004G009082F03AtanRatio = q11EdgeS004G009082F03AtanDown := by
  have hBridge1 : q11EdgeS004G009082F03AtanRatio = N3.frac (56073857431250000000) (487146119076988002669) := rfl
  have hInt2 : 0 < (487146119076988002669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126561324919 : Int) * 487146119076988002669 ≤ (56073857431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380498528743851791189 rfl
  have hInt4 : (56073857431250000000 : Int) * 1099511627776 < ((126561324919 : Int)+1) * 487146119076988002669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106647590333136211479 rfl
  have hBridge5 : (rdn q11EdgeS004G009082F03AtanRatio) = N3.frac (126561324919) 1099511627776 := root129_rdn_cert (126561324919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126561324919 : Int) * 1099511627776 = (126561324919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082F03AtanRatio) = q11EdgeS004G009082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082F03AtanUp_exact : rup q11EdgeS004G009082F03AtanRatio = q11EdgeS004G009082F03AtanUp := by
  have hBridge1 : q11EdgeS004G009082F03AtanRatio = N3.frac (56073857431250000000) (487146119076988002669) := rfl
  have hInt2 : 0 < (487146119076988002669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126561324920 : Int)-1) * 487146119076988002669 < (56073857431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380498528743851791188 rfl
  have hInt4 : (56073857431250000000 : Int) * 1099511627776 ≤ (126561324920 : Int) * 487146119076988002669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106647590333136211480 rfl
  have hBridge5 : (rup q11EdgeS004G009082F03AtanRatio) = N3.frac (126561324920) 1099511627776 := root129_rup_cert (126561324920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F03AtanUp = N3.frac (15820165615) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126561324920 : Int) * 137438953472 = (15820165615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082F03AtanRatio) = q11EdgeS004G009082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082F03AtanH0 : Rat := ((8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G009082F03AtanH1 : Rat := ((2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G009082F03AtanH2 : Rat := ((1212955190067372009352302722942925813537707737231499413141708754409431147893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G009082F03AtanH3 : Rat := ((143213775263331591563429122842414843236491854601375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G009082F03AtanH4 : Rat := ((13154024095073646708558887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F03AtanP1 : Rat := ((16017768965252690356561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082F03AtanP2 : Rat := ((256568922624212242727218992275028925315746721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082F03AtanP3 : Rat := ((4109661726258425711669479146648015510617778817148938443437456586481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082F03AtanP4 : Rat := ((65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082F03AtanP5 : Rat := ((1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082F03AtanP6 : Rat := ((16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082F03AtanH6_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 6 0 = q11EdgeS004G009082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082F03AtanH5_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 5 1 = q11EdgeS004G009082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16017768965252690356561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH6)) = q11EdgeS004G009082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F03AtanDown ^ 2) 5 0 q11EdgeS004G009082F03AtanH6 q11EdgeS004G009082F03AtanH5 q11EdgeS004G009082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d28dc5a0f4a42e3e : q11EdgeS004G009082F03AtanH4 = N3.frac (13154024095073646708558887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanH4_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 4 2 = q11EdgeS004G009082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH4 = N3.frac (13154024095073646708558887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d28dc5a0f4a42e3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16017768965252690356561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16017768965252690356561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH5) = N3.frac (-16017768965252690356561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16017768965252690356561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13154024095073646708558887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH5)) = N3.frac (13154024095073646708558887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13154024095073646708558887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13154024095073646708558887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH5)) = q11EdgeS004G009082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F03AtanDown ^ 2) 4 1 q11EdgeS004G009082F03AtanH5 q11EdgeS004G009082F03AtanH4 q11EdgeS004G009082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a3afc794cd11748d : q11EdgeS004G009082F03AtanH3 = N3.frac (143213775263331591563429122842414843236491854601375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanH3_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 3 3 = q11EdgeS004G009082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH3 = N3.frac (143213775263331591563429122842414843236491854601375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3afc794cd11748d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F03AtanH4 = N3.frac (13154024095073646708558887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d28dc5a0f4a42e3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16017768965252690356561 : Int) * (13154024095073646708558887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-210698118918256762676525085213882244206495307607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH4) = N3.frac (-210698118918256762676525085213882244206495307607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-210698118918256762676525085213882244206495307607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143213775263331591563429122842414843236491854601375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH4)) = N3.frac (143213775263331591563429122842414843236491854601375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143213775263331591563429122842414843236491854601375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143213775263331591563429122842414843236491854601375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH4)) = q11EdgeS004G009082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F03AtanDown ^ 2) 3 2 q11EdgeS004G009082F03AtanH4 q11EdgeS004G009082F03AtanH3 q11EdgeS004G009082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3134e5c8700e7de1 : q11EdgeS004G009082F03AtanH2 = N3.frac (1212955190067372009352302722942925813537707737231499413141708754409431147893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanH2_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 2 4 = q11EdgeS004G009082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH2 = N3.frac (1212955190067372009352302722942925813537707737231499413141708754409431147893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3134e5c8700e7de1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F03AtanH3 = N3.frac (143213775263331591563429122842414843236491854601375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a3afc794cd11748d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16017768965252690356561 : Int) * (143213775263331591563429122842414843236491854601375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2293965164809666209784489014383343586147720660660904967312868617270871375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH3) = N3.frac (-2293965164809666209784489014383343586147720660660904967312868617270871375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2293965164809666209784489014383343586147720660660904967312868617270871375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212955190067372009352302722942925813537707737231499413141708754409431147893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH3)) = N3.frac (1212955190067372009352302722942925813537707737231499413141708754409431147893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212955190067372009352302722942925813537707737231499413141708754409431147893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212955190067372009352302722942925813537707737231499413141708754409431147893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH3)) = q11EdgeS004G009082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F03AtanDown ^ 2) 2 3 q11EdgeS004G009082F03AtanH3 q11EdgeS004G009082F03AtanH2 q11EdgeS004G009082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a4de32dc5570805 : q11EdgeS004G009082F03AtanH1 = N3.frac (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanH1_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 1 5 = q11EdgeS004G009082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH1 = N3.frac (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a4de32dc5570805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F03AtanH2 = N3.frac (1212955190067372009352302722942925813537707737231499413141708754409431147893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3134e5c8700e7de1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16017768965252690356561 : Int) * (1212955190067372009352302722942925813537707737231499413141708754409431147893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19428835999703329709983644065495654964108530969742500689176611715155633778397354878487261693875973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH2) = N3.frac (-19428835999703329709983644065495654964108530969742500689176611715155633778397354878487261693875973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19428835999703329709983644065495654964108530969742500689176611715155633778397354878487261693875973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH2)) = N3.frac (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH2)) = q11EdgeS004G009082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F03AtanDown ^ 2) 1 4 q11EdgeS004G009082F03AtanH2 q11EdgeS004G009082F03AtanH1 q11EdgeS004G009082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05585a01cd490734 : q11EdgeS004G009082F03AtanH0 = N3.frac (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanH0_exact : hsum (-q11EdgeS004G009082F03AtanDown ^ 2) 0 6 = q11EdgeS004G009082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge8 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (-16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F03AtanH0 = N3.frac (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05585a01cd490734
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F03AtanH1 = N3.frac (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a4de32dc5570805
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16017768965252690356561 : Int) * (2447636190488947815456266426560337037402015192352191448599656445319508149498242480398033948717869307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39205671010243190555626191622546984287867388063278887147173383976937419437407417038430105216404104778295558438978027973227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH1) = N3.frac (-39205671010243190555626191622546984287867388063278887147173383976937419437407417038430105216404104778295558438978027973227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39205671010243190555626191622546984287867388063278887147173383976937419437407417038430105216404104778295558438978027973227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH1)) = N3.frac (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F03AtanDown ^ 2)) * q11EdgeS004G009082F03AtanH1)) = q11EdgeS004G009082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F03AtanDown ^ 2) 0 5 q11EdgeS004G009082F03AtanH1 q11EdgeS004G009082F03AtanH0 q11EdgeS004G009082F03AtanH1_exact hBridge33
theorem q11EdgeS004G009082F03AtanP0_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56d7d719ed09a5ba : q11EdgeS004G009082F03AtanP1 = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanP1_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP1 = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56d7d719ed09a5ba
  have hBridge2 : q11EdgeS004G009082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge10 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16017768965252690356561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03AtanP0 * (q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16017768965252690356561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16017768965252690356561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F03AtanP0 * (q11EdgeS004G009082F03AtanDown ^ 2)) = q11EdgeS004G009082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03AtanDown ^ 2) 0 q11EdgeS004G009082F03AtanP0 q11EdgeS004G009082F03AtanP1 q11EdgeS004G009082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13a4ce3864e9d99a : q11EdgeS004G009082F03AtanP2 = N3.frac (256568922624212242727218992275028925315746721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanP2_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP2 = N3.frac (256568922624212242727218992275028925315746721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13a4ce3864e9d99a
  have hBridge2 : q11EdgeS004G009082F03AtanP1 = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56d7d719ed09a5ba
  have hBridge3 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge10 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16017768965252690356561 : Int) * (16017768965252690356561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (256568922624212242727218992275028925315746721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03AtanP1 * (q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (256568922624212242727218992275028925315746721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256568922624212242727218992275028925315746721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (256568922624212242727218992275028925315746721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F03AtanP1 * (q11EdgeS004G009082F03AtanDown ^ 2)) = q11EdgeS004G009082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03AtanDown ^ 2) 1 q11EdgeS004G009082F03AtanP1 q11EdgeS004G009082F03AtanP2 q11EdgeS004G009082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c06fc5044a9e01 : q11EdgeS004G009082F03AtanP3 = N3.frac (4109661726258425711669479146648015510617778817148938443437456586481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanP3_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP3 = N3.frac (4109661726258425711669479146648015510617778817148938443437456586481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c06fc5044a9e01
  have hBridge2 : q11EdgeS004G009082F03AtanP2 = N3.frac (256568922624212242727218992275028925315746721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13a4ce3864e9d99a
  have hBridge3 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge10 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256568922624212242727218992275028925315746721 : Int) * (16017768965252690356561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4109661726258425711669479146648015510617778817148938443437456586481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03AtanP2 * (q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (4109661726258425711669479146648015510617778817148938443437456586481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4109661726258425711669479146648015510617778817148938443437456586481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4109661726258425711669479146648015510617778817148938443437456586481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F03AtanP2 * (q11EdgeS004G009082F03AtanDown ^ 2)) = q11EdgeS004G009082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03AtanDown ^ 2) 2 q11EdgeS004G009082F03AtanP2 q11EdgeS004G009082F03AtanP3 q11EdgeS004G009082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_877ca57e7454ace8 : q11EdgeS004G009082F03AtanP4 = N3.frac (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanP4_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP4 = N3.frac (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_877ca57e7454ace8
  have hBridge2 : q11EdgeS004G009082F03AtanP3 = N3.frac (4109661726258425711669479146648015510617778817148938443437456586481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c06fc5044a9e01
  have hBridge3 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge10 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4109661726258425711669479146648015510617778817148938443437456586481 : Int) * (16017768965252690356561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03AtanP3 * (q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F03AtanP3 * (q11EdgeS004G009082F03AtanDown ^ 2)) = q11EdgeS004G009082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03AtanDown ^ 2) 3 q11EdgeS004G009082F03AtanP3 q11EdgeS004G009082F03AtanP4 q11EdgeS004G009082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9663350515a60ac : q11EdgeS004G009082F03AtanP5 = N3.frac (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanP5_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP5 = N3.frac (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9663350515a60ac
  have hBridge2 : q11EdgeS004G009082F03AtanP4 = N3.frac (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_877ca57e7454ace8
  have hBridge3 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge10 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65827612056549008821090757782405557488959726561903740992679098106185051597505841822251841 : Int) * (16017768965252690356561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03AtanP4 * (q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F03AtanP4 * (q11EdgeS004G009082F03AtanDown ^ 2)) = q11EdgeS004G009082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03AtanDown ^ 2) 4 q11EdgeS004G009082F03AtanP4 q11EdgeS004G009082F03AtanP5 q11EdgeS004G009082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2d3342c16478ac2 : q11EdgeS004G009082F03AtanP6 = N3.frac (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanP6_exact : (q11EdgeS004G009082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G009082F03AtanP6 = N3.frac (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2d3342c16478ac2
  have hBridge2 : q11EdgeS004G009082F03AtanP5 = N3.frac (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9663350515a60ac
  have hBridge3 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126561324919 : Int) * (126561324919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16017768965252690356561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F03AtanDown ^ 2) = (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanDown) := pow_two q11EdgeS004G009082F03AtanDown
  have hBridge10 : (q11EdgeS004G009082F03AtanDown ^ 2) = N3.frac (16017768965252690356561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1054411481456084541258107328989520519631160184232341110915830068799841067416556545074286519012259848686228678801 : Int) * (16017768965252690356561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F03AtanP5 * (q11EdgeS004G009082F03AtanDown ^ 2)) = N3.frac (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F03AtanP5 * (q11EdgeS004G009082F03AtanDown ^ 2)) = q11EdgeS004G009082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F03AtanDown ^ 2) 5 q11EdgeS004G009082F03AtanP5 q11EdgeS004G009082F03AtanP6 q11EdgeS004G009082F03AtanP5_exact hBridge19
def q11EdgeS004G009082F03AtanSeries : QI := ⟨((17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Rat) / (45045 * 2 ^ 520)), ((17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G009082F03AtanShifted : QI := ⟨((17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Rat) / (45045 * 2 ^ 520)), ((17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G009082F03AtanPositive : QI := ⟨((4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G009082F03AtanValue : QI := ⟨((1601102061077 : Rat) / 1099511627776), ((1601102061079 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_63174447b4da7349 : q11EdgeS004G009082F03AtanSeries.lo = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0c4959939c69e92 : q11EdgeS004G009082F03AtanSeries.hi = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanSeries_exact : atser q11EdgeS004G009082F03AtanRatio = q11EdgeS004G009082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082F03AtanRatio q11EdgeS004G009082F03AtanDown q11EdgeS004G009082F03AtanUp q11EdgeS004G009082F03AtanH0 q11EdgeS004G009082F03AtanP6 q11EdgeS004G009082F03AtanSeries
    q11EdgeS004G009082F03AtanDown_exact q11EdgeS004G009082F03AtanUp_exact q11EdgeS004G009082F03AtanH0_exact q11EdgeS004G009082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03AtanDown = N3.frac (126561324919) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082F03AtanUp = N3.frac (15820165615) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G009082F03AtanH0 = N3.frac (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05585a01cd490734
  have hBridge7 : q11EdgeS004G009082F03AtanP6 = N3.frac (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2d3342c16478ac2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126561324919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126561324919 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (126561324919 : Int) * (8908290156560895072602133739367889160264563184089980584811061286436406590850947322353291043899273481147108932446592036574613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1127445004977232820893064743000831881687421445143217244126674363697900182175479836763307899515908643755499474436860356355157527679681347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanH0) = N3.frac (1127445004977232820893064743000831881687421445143217244126674363697900182175479836763307899515908643755499474436860356355157527679681347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126561324919 : Int) * (16889319504273383588591523871120857846073040117878499662880982328621008995941709155524150736242097987523753200886518243221608631963361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) = N3.frac (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) / (13 : Rat)) = N3.frac (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1127445004977232820893064743000831881687421445143217244126674363697900182175479836763307899515908643755499474436860356355157527679681347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanH0) - ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) / (13 : Rat))) = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1127445004977232820893064743000831881687421445143217244126674363697900182175479836763307899515908643755499474436860356355157527679681347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2137534653441147709359254074222271570574860518564942856798111968118500752745000604816489145081069232445229737087764914226991079391770020424292759 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17718965897270177702312787770390854386620140207575992431366603098208727809582352538538159181753102844657507032082724962739975309659983242675426259155842602097871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanH0) + ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) / (13 : Rat))) = N3.frac (17718965897270177702312787770390854386620140207575992431366603098208727809582352538538159181753102844657507032082724962739975309659983242675426259155842602097871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15820165615 : Int) * 1099511627776 - (126561324919 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G009082F03AtanUp - q11EdgeS004G009082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17718965897270177702312787770390854386620140207575992431366603098208727809582352538538159181753102844657507032082724962739975309659983242675426259155842602097871 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanH0) + ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F03AtanUp - q11EdgeS004G009082F03AtanDown)) = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082F03AtanSeries.lo = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63174447b4da7349
  have hBridge52 : q11EdgeS004G009082F03AtanSeries.hi = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c4959939c69e92
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanH0) - ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) / (13 : Rat))) = q11EdgeS004G009082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanH0) + ((q11EdgeS004G009082F03AtanDown * q11EdgeS004G009082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F03AtanUp - q11EdgeS004G009082F03AtanDown)) = q11EdgeS004G009082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14df3d1a3480b1bd : q11EdgeS004G009082F03AtanShifted.lo = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5bd632685b22f49 : q11EdgeS004G009082F03AtanShifted.hi = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanShifted_exact : atanS q11EdgeS004G009082F03AtanReduced = q11EdgeS004G009082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082F03AtanReduced q11EdgeS004G009082F03AtanRatio q11EdgeS004G009082F03AtanIndex q11EdgeS004G009082F03AtanSeries q11EdgeS004G009082F03AtanShifted
    q11EdgeS004G009082F03AtanIndex_exact q11EdgeS004G009082F03AtanRatio_exact q11EdgeS004G009082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03AtanSeries.lo = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63174447b4da7349
  have hBridge5 : q11EdgeS004G009082F03AtanSeries.hi = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c4959939c69e92
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G009082F03AtanSeries.lo) = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G009082F03AtanSeries.hi) = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G009082F03AtanShifted.lo = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14df3d1a3480b1bd
  have hBridge17 : q11EdgeS004G009082F03AtanShifted.hi = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5bd632685b22f49
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G009082F03AtanSeries.lo) = q11EdgeS004G009082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G009082F03AtanSeries.hi) = q11EdgeS004G009082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G009082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_980d26b3b59b3ade : q11EdgeS004G009082F03AtanPositive.lo = N3.frac (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37b9c4823c6949b2 : q11EdgeS004G009082F03AtanPositive.hi = N3.frac (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F03AtanPositive_exact : atanP q11EdgeS004G009082F03AtanMagnitude = q11EdgeS004G009082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082F03AtanMagnitude q11EdgeS004G009082F03AtanReduced q11EdgeS004G009082F03AtanShifted q11EdgeS004G009082F03AtanPositive
    q11EdgeS004G009082F03AtanReduced_exact q11EdgeS004G009082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03AtanMagnitude = N3.frac (487146119076988002669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (487146119076988002669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431072261645738002668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082F03AtanShifted.lo = N3.frac (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14df3d1a3480b1bd
  have hBridge24 : q11EdgeS004G009082F03AtanShifted.hi = N3.frac (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5bd632685b22f49
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17718965897410796865761771640453438433836173383818438034702946723699178534828677408513295524111422033070002027923619366852339070988308696739899799967464443075791 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F03AtanShifted.hi) = N3.frac (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17718965897255364587164440616764994755885779865591908647972948044211116893643291328321636327561724574882095222301879520661957098804390194495241292914302253278001 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F03AtanShifted.lo) = N3.frac (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082F03AtanPositive.lo = N3.frac (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_980d26b3b59b3ade
  have hBridge46 : q11EdgeS004G009082F03AtanPositive.hi = N3.frac (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37b9c4823c6949b2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F03AtanShifted.hi) = q11EdgeS004G009082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F03AtanShifted.lo) = q11EdgeS004G009082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082F03AtanValue_exact : atanI q11EdgeS004G009082F03AtanArgument = q11EdgeS004G009082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082F03AtanArgument q11EdgeS004G009082F03AtanMagnitude q11EdgeS004G009082F03AtanPositive q11EdgeS004G009082F03AtanValue
    q11EdgeS004G009082F03AtanMagnitude_exact q11EdgeS004G009082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03AtanArgument = N3.frac (487146119076988002669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (487146119076988002669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487146119076988002669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F03AtanPositive.lo = N3.frac (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_980d26b3b59b3ade
  have hBridge10 : q11EdgeS004G009082F03AtanPositive.hi = N3.frac (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37b9c4823c6949b2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1601102061077 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2506623531410970918077118086764304244562119990982884981343165960584289024254283944737169963228566485839710471998390374556157787793788255352499631950029010880112748749737951232 rfl
  have hInt13 : (4294312141899321430638724973275612680242465897354057315615357316704396887127592082831266791878550505860422789898903440406621285005774149322435238801861133453868816984759280557 : Int) * 1099511627776 < ((1601102061077 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 442374067242663292617764511107679831669852828297312087502331232933517912926687361757168062947840569337523341732128493416046038628399895249244038555239827519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G009082F03AtanPositive.lo) = N3.frac (1601102061077) 1099511627776 := root129_rdn_cert (1601102061077 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1601102061079 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2817277088219121967300768334998613409985376962721430354867930015460512756998315217576516864870705779338887370271845837437400407231494186143867146392220198585878453218101428223 rfl
  have hInt17 : (4294312141902286066094245470601317292296886231635274562250980351414812720059126279617941123129505439033746584324023372529095244986748187262848979092060037116533869260625468499 : Int) * 1099511627776 ≤ (1601102061079 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131720510434512243394114262873370666246595856558766713977567178057294180182656088917821161305701275838346443458673030534803419190693964457876524113048639814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G009082F03AtanPositive.hi) = N3.frac (1601102061079) 1099511627776 := root129_rup_cert (1601102061079 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082F03AtanValue.lo = N3.frac (1601102061077) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082F03AtanValue.hi = N3.frac (1601102061079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601102061077 : Int) * 1099511627776 = (1601102061077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082F03AtanPositive.lo) = q11EdgeS004G009082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601102061079 : Int) * 1099511627776 = (1601102061079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082F03AtanPositive.hi) = q11EdgeS004G009082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082F03 : EV := ⟨⟨((710692498919 : Rat) / 137438953472), ((88836562365 : Rat) / 17179869184)⟩, ⟨((3833183877507 : Rat) / 2199023255552), ((3833183877509 : Rat) / 2199023255552)⟩, ⟨((1601102061077 : Rat) / 1099511627776), ((1601102061079 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082F03AtU_exact : edge q11EdgeS004G009082F03U q11EdgeS004G009082Y = q11EdgeS004G009082F03 := by
  refine q11Edge082_exact q11EdgeS004G009082F03U q11EdgeS004G009082Y q11EdgeS004G009082F03LogArgument q11EdgeS004G009082F03AtanArgument q11EdgeS004G009082F03LogValue q11EdgeS004G009082F03AtanValue q11EdgeS004G009082F03
    q11EdgeS004G009082F03LogArgument_exact q11EdgeS004G009082F03AtanArgument_exact q11EdgeS004G009082F03LogValue_exact q11EdgeS004G009082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F03U = N3.frac (487146119076988002669) (85799672839270405000) := rfl
  have hBridge5 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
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
  have hInt17 : 0 < (85799672839270405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85799672839270404999 rfl
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (487146119076988002669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487146119076988002669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082F03LogValue.lo = N3.frac (3833183877507) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082F03LogValue.hi = N3.frac (3833183877509) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3833183877507 : Int) * (2199023255552 : Int) = (3833183877507 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) = N3.frac (3833183877507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3833183877509 : Int) * (2199023255552 : Int) = (3833183877509 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) = N3.frac (3833183877509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082F03AtanValue.lo = N3.frac (1601102061077) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082F03AtanValue.hi = N3.frac (1601102061079) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3833183877507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1634160621955 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) - (1 : Rat)) = N3.frac (1634160621955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (487146119076988002669 : Int) * (1634160621955 : Int) * (37735095178461783447109107712000 : Int) = (159215000986763040993929247999579 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) - (1 : Rat))) = N3.frac (159215000986763040993929247999579) (37735095178461783447109107712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1601102061077 : Int) * (1179221724326930732722159616 : Int) = (1122249608821402847855703125 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.lo) = N3.frac (1122249608821402847855703125) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((159215000986763040993929247999579 : Int) * 1179221724326930732722159616 + (1122249608821402847855703125 : Int) * 37735095178461783447109107712000) * (37735095178461783447109107712000 : Int) = (195126988469047932125311747999579 : Int) * 37735095178461783447109107712000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.lo)) = N3.frac (195126988469047932125311747999579) (37735095178461783447109107712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3833183877509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1634160621957 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) - (1 : Rat)) = N3.frac (1634160621957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (487146119076988002669 : Int) * (1634160621957 : Int) * (188675475892308917235545538560000 : Int) = (796075004934789497207800216003233 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) - (1 : Rat))) = N3.frac (796075004934789497207800216003233) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1601102061079 : Int) * (1179221724326930732722159616 : Int) = (1122249608822804694291484375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.hi) = N3.frac (1122249608822804694291484375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((796075004934789497207800216003233 : Int) * 1179221724326930732722159616 + (1122249608822804694291484375 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (975634942346438248294437716003233 : Int) * 188675475892308917235545538560000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.hi)) = N3.frac (975634942346438248294437716003233) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37735095178461783447109107712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5685539991352 : Int) * 37735095178461783447109107712000 ≤ (195126988469047932125311747999579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13168887529070244188101546082304 rfl
  have hInt80 : (195126988469047932125311747999579 : Int) * 1099511627776 < ((5685539991352 : Int)+1) * 37735095178461783447109107712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24566207649391539259007561629695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.lo))) = N3.frac (5685539991352) 1099511627776 := root129_rdn_cert (5685539991352 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5685539991360 : Int)-1) * 188675475892308917235545538560000 < (975634942346438248294437716003233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62977184141041377288919405559807 rfl
  have hInt84 : (975634942346438248294437716003233 : Int) * 1099511627776 ≤ (5685539991360 : Int) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125698291751267539946626133000192 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.hi))) = N3.frac (5685539991360) 1099511627776 := root129_rup_cert (5685539991360 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082F03.g.lo = N3.frac (710692498919) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5685539991352 : Int) * 137438953472 = (710692498919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.lo))) = q11EdgeS004G009082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082F03.g.hi = N3.frac (88836562365) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5685539991360 : Int) * 17179869184 = (88836562365 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F03AtanValue.hi))) = q11EdgeS004G009082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082F03.l.lo = N3.frac (3833183877507) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3833183877507 : Int) * 2199023255552 = (3833183877507 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.lo) = q11EdgeS004G009082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082F03.l.hi = N3.frac (3833183877509) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3833183877509 : Int) * 2199023255552 = (3833183877509 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F03LogValue.hi) = q11EdgeS004G009082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082F03.a.lo = N3.frac (1601102061077) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1601102061077 : Int) * 1099511627776 = (1601102061077 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082F03AtanValue.lo = q11EdgeS004G009082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082F03.a.hi = N3.frac (1601102061079) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1601102061079 : Int) * 1099511627776 = (1601102061079 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082F03AtanValue.hi = q11EdgeS004G009082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082F03_exact : edge (q11EdgeS004G009082X + frequencyEdge 3) q11EdgeS004G009082Y = q11EdgeS004G009082F03 := by
  rw [q11EdgeS004G009082F03U_exact]
  exact q11EdgeS004G009082F03AtU_exact

end Li2Lean.P0.Q11Data
end
