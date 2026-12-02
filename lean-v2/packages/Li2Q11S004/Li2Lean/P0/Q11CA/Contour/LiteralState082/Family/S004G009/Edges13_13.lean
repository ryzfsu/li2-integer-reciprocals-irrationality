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
def q11EdgeS004G009082F04U : Rat := ((572945791916258407669 : Rat) / 85799672839270405000)
def q11EdgeS004G009082F04LogArgument : Rat := ((331411157961768628972637374482131398013561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082F04AtanArgument : Rat := ((572945791916258407669 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082F04U_exact : q11EdgeS004G009082X + frequencyEdge 4 = q11EdgeS004G009082F04U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 2 + (9 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (572945791916258407669 : Int) * 85799672839270405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G009082X + frequencyEdge 4) = N3.frac (572945791916258407669) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082F04U = N3.frac (572945791916258407669) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (572945791916258407669 : Int) * 85799672839270405000 = (572945791916258407669 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X + frequencyEdge 4) = q11EdgeS004G009082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082F04LogArgument_exact : q11EdgeS004G009082F04U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082F04LogArgument := by
  have hBridge1 : q11EdgeS004G009082F04U = N3.frac (572945791916258407669) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572945791916258407669 : Int) * (572945791916258407669 : Int) * (7361583859325835640989132708864025000000 : Int) = (328266880474548478124160811982131398013561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082F04U * q11EdgeS004G009082F04U) = N3.frac (328266880474548478124160811982131398013561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04U ^ 2) = (q11EdgeS004G009082F04U * q11EdgeS004G009082F04U) := pow_two q11EdgeS004G009082F04U
  have hBridge8 : (q11EdgeS004G009082F04U ^ 2) = N3.frac (328266880474548478124160811982131398013561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((328266880474548478124160811982131398013561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (331411157961768628972637374482131398013561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082F04U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (331411157961768628972637374482131398013561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082F04LogArgument = N3.frac (331411157961768628972637374482131398013561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331411157961768628972637374482131398013561 : Int) * 7361583859325835640989132708864025000000 = (331411157961768628972637374482131398013561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082F04U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082F04AtanArgument_exact : q11EdgeS004G009082F04U / q11EdgeS004G009082Y = q11EdgeS004G009082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G009082F04U = N3.frac (572945791916258407669) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (572945791916258407669 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (572945791916258407669 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082F04U / q11EdgeS004G009082Y) = N3.frac (572945791916258407669) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082F04AtanArgument = N3.frac (572945791916258407669) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (572945791916258407669 : Int) * 56073857431250000000 = (572945791916258407669 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082F04U / q11EdgeS004G009082Y) = q11EdgeS004G009082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082F04LogK : Int := 6
def q11EdgeS004G009082F04LogDown : Rat := ((386710281965 : Rat) / 549755813888)
def q11EdgeS004G009082F04LogUp : Rat := ((773420563931 : Rat) / 1099511627776)
def q11EdgeS004G009082F04LogY : Rat := ((-163045531923 : Rat) / 936466095853)
theorem q11EdgeS004G009082F04LogK_exact : logRed q11EdgeS004G009082F04LogArgument = q11EdgeS004G009082F04LogK := by
  have hBridge1 : q11EdgeS004G009082F04LogArgument = N3.frac (331411157961768628972637374482131398013561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9729094926599984961387233773690204041 : Int) * 331411157961768628972637374482131398013561 + (-437994143265760395994718504841144372167 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082F04LogArgument.num = (331411157961768628972637374482131398013561 : Int) ∧ q11EdgeS004G009082F04LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (9729094926599984961387233773690204041) (-437994143265760395994718504841144372167) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 331411157961768628972637374482131398013561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (331411157961768628972637374482131398013561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 331411157961768628972637374482131398013561 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (331411157961768628972637374482131398013561 : Int) * 1 * (235570683498426740511652246683648800000000 : Int) = (331411157961768628972637374482131398013561 : Int) * 7361583859325835640989132708864025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082F04LogArgument / pow2z (5 : Int)) = N3.frac (331411157961768628972637374482131398013561) (235570683498426740511652246683648800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (235570683498426740511652246683648800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235570683498426740511652246683648799999999 rfl
  have hInt41 : (4 : Int) * 235570683498426740511652246683648800000000 < (331411157961768628972637374482131398013561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51950739891598924871303136711798994040682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G009082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G009082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 331411157961768628972637374482131398013561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G009082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G009082F04LogDown_exact : rdn (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK) = q11EdgeS004G009082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogArgument = N3.frac (331411157961768628972637374482131398013561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (471141366996853481023304493367297600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331411157961768628972637374482131398013561 : Int) * 1 * (471141366996853481023304493367297600000000 : Int) = (331411157961768628972637374482131398013561 : Int) * 7361583859325835640989132708864025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK) = N3.frac (331411157961768628972637374482131398013561) (471141366996853481023304493367297600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (471141366996853481023304493367297600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (773420563930 : Int) * 471141366996853481023304493367297600000000 ≤ (331411157961768628972637374482131398013561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215777788968599448384924043673420032270336 rfl
  have hInt18 : (331411157961768628972637374482131398013561 : Int) * 1099511627776 < ((773420563930 : Int)+1) * 471141366996853481023304493367297600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255363578028254032638380449693877567729663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK)) = N3.frac (773420563930) 1099511627776 := root129_rdn_cert (773420563930 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F04LogDown = N3.frac (386710281965) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773420563930 : Int) * 549755813888 = (386710281965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK)) = q11EdgeS004G009082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F04LogUp_exact : rup (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK) = q11EdgeS004G009082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogArgument = N3.frac (331411157961768628972637374482131398013561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (471141366996853481023304493367297600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331411157961768628972637374482131398013561 : Int) * 1 * (471141366996853481023304493367297600000000 : Int) = (331411157961768628972637374482131398013561 : Int) * 7361583859325835640989132708864025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK) = N3.frac (331411157961768628972637374482131398013561) (471141366996853481023304493367297600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (471141366996853481023304493367297600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((773420563931 : Int)-1) * 471141366996853481023304493367297600000000 < (331411157961768628972637374482131398013561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215777788968599448384924043673420032270335 rfl
  have hInt18 : (331411157961768628972637374482131398013561 : Int) * 1099511627776 ≤ (773420563931 : Int) * 471141366996853481023304493367297600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255363578028254032638380449693877567729664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK)) = N3.frac (773420563931) 1099511627776 := root129_rup_cert (773420563931 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F04LogUp = N3.frac (773420563931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773420563931 : Int) * 1099511627776 = (773420563931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082F04LogArgument / pow2z q11EdgeS004G009082F04LogK)) = q11EdgeS004G009082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F04LogY_exact : logCoordinate q11EdgeS004G009082F04LogDown = q11EdgeS004G009082F04LogY := by
  have hBridge1 : q11EdgeS004G009082F04LogDown = N3.frac (386710281965) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((386710281965 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-163045531923 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082F04LogDown - (1 : Rat)) = N3.frac (-163045531923) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((386710281965 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (936466095853 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082F04LogDown + (1 : Rat)) = N3.frac (936466095853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-163045531923 : Int) * 549755813888 * (936466095853 : Int) = (-163045531923 : Int) * 549755813888 * (936466095853 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082F04LogDown - (1 : Rat)) / (q11EdgeS004G009082F04LogDown + (1 : Rat))) = N3.frac (-163045531923) (936466095853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082F04LogDown = ((q11EdgeS004G009082F04LogDown - (1 : Rat)) / (q11EdgeS004G009082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082F04LogDown = N3.frac (-163045531923) (936466095853) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt23 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-163045531923 : Int) * 936466095853 = (-163045531923 : Int) * 936466095853 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082F04LogDown = q11EdgeS004G009082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082F04LogH0 : Rat := ((201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668 : Rat) / 199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865)
def q11EdgeS004G009082F04LogH1 : Rat := ((231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121 : Rat) / 683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955)
def q11EdgeS004G009082F04LogH2 : Rat := ((53084601529171041767382918652910190024717499047067788736419886495680127328 : Rat) / 259664800273727180226935867748411540410180582774772696025450528288019948665)
def q11EdgeS004G009082F04LogH3 : Rat := ((8664220346072112809114287190758860390241101580711 : Rat) / 59218712334716844841178987478650580317962706999837)
def q11EdgeS004G009082F04LogH4 : Rat := ((9885910844824248130475060 : Rat) / 86819906119533858195963291)
def q11EdgeS004G009082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F04LogP1 : Rat := ((26583845480054012077929 : Rat) / 876968748682160183797609)
def q11EdgeS004G009082F04LogP2 : Rat := ((706700840507388127867439426126402208368929041 : Rat) / 769074186165153829106220616605851692441074116881)
def q11EdgeS004G009082F04LogP3 : Rat := ((18786825944672701170484466474866776810475998733711404971344763236089 : Rat) / 674454026685005662927106149995874130935533981233175833832339034514337529)
def q11EdgeS004G009082F04LogP4 : Rat := ((499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681 : Rat) / 591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161)
def q11EdgeS004G009082F04LogP5 : Rat := ((13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649 : Rat) / 518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049)
def q11EdgeS004G009082F04LogP6 : Rat := ((352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921 : Rat) / 454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841)
theorem q11EdgeS004G009082F04LogH6_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 6 0 = q11EdgeS004G009082F04LogH6 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082F04LogH5_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 5 1 = q11EdgeS004G009082F04LogH5 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26583845480054012077929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 876968748682160183797609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH6)) = q11EdgeS004G009082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 5 0 q11EdgeS004G009082F04LogH6 q11EdgeS004G009082F04LogH5 q11EdgeS004G009082F04LogH6_exact hBridge32
theorem q11EdgeS004G009082F04LogH4_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 4 2 = q11EdgeS004G009082F04LogH4 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH4 = N3.frac (9885910844824248130475060) (86819906119533858195963291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9646656235503762021773699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26583845480054012077929 : Int) * (1 : Int) * (9646656235503762021773699 : Int) = (26583845480054012077929 : Int) * 876968748682160183797609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH5) = N3.frac (26583845480054012077929) (9646656235503762021773699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9646656235503762021773699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86819906119533858195963291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9646656235503762021773699 + (26583845480054012077929 : Int) * 9) * (86819906119533858195963291 : Int) = (9885910844824248130475060 : Int) * 9 * 9646656235503762021773699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH5)) = N3.frac (9885910844824248130475060) (86819906119533858195963291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86819906119533858195963291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86819906119533858195963291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9885910844824248130475060 : Int) * 86819906119533858195963291 = (9885910844824248130475060 : Int) * 86819906119533858195963291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH5)) = q11EdgeS004G009082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 4 1 q11EdgeS004G009082F04LogH5 q11EdgeS004G009082F04LogH4 q11EdgeS004G009082F04LogH5_exact hBridge32
theorem q11EdgeS004G009082F04LogH3_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 3 3 = q11EdgeS004G009082F04LogH3 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH3 = N3.frac (8664220346072112809114287190758860390241101580711) (59218712334716844841178987478650580317962706999837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F04LogH4 = N3.frac (9885910844824248130475060) (86819906119533858195963291) := rfl
  have hInt19 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86819906119533858195963291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8459816047816692120168426782664368616851815285691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26583845480054012077929 : Int) * (9885910844824248130475060 : Int) * (8459816047816692120168426782664368616851815285691 : Int) = (29200614036488669849408629727784539055612327860 : Int) * 876968748682160183797609 * 86819906119533858195963291 := rfl
  have hBridge23 : ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH4) = N3.frac (29200614036488669849408629727784539055612327860) (8459816047816692120168426782664368616851815285691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8459816047816692120168426782664368616851815285691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59218712334716844841178987478650580317962706999837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8459816047816692120168426782664368616851815285691 + (29200614036488669849408629727784539055612327860 : Int) * 7) * (59218712334716844841178987478650580317962706999837 : Int) = (8664220346072112809114287190758860390241101580711 : Int) * 7 * 8459816047816692120168426782664368616851815285691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH4)) = N3.frac (8664220346072112809114287190758860390241101580711) (59218712334716844841178987478650580317962706999837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59218712334716844841178987478650580317962706999837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59218712334716844841178987478650580317962706999837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8664220346072112809114287190758860390241101580711 : Int) * 59218712334716844841178987478650580317962706999837 = (8664220346072112809114287190758860390241101580711 : Int) * 59218712334716844841178987478650580317962706999837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH4)) = q11EdgeS004G009082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 3 2 q11EdgeS004G009082F04LogH4 q11EdgeS004G009082F04LogH3 q11EdgeS004G009082F04LogH4_exact hBridge32
theorem q11EdgeS004G009082F04LogH2_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 2 4 = q11EdgeS004G009082F04LogH2 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH2 = N3.frac (53084601529171041767382918652910190024717499047067788736419886495680127328) (259664800273727180226935867748411540410180582774772696025450528288019948665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F04LogH3 = N3.frac (8664220346072112809114287190758860390241101580711) (59218712334716844841178987478650580317962706999837) := rfl
  have hInt19 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59218712334716844841178987478650580317962706999837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51932960054745436045387173549682308082036116554954539205090105657603989733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26583845480054012077929 : Int) * (8664220346072112809114287190758860390241101580711 : Int) * (51932960054745436045387173549682308082036116554954539205090105657603989733 : Int) = (230328294885121144399149020645576388536276498422649906265956167615227519 : Int) * 876968748682160183797609 * 59218712334716844841178987478650580317962706999837 := rfl
  have hBridge23 : ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH3) = N3.frac (230328294885121144399149020645576388536276498422649906265956167615227519) (51932960054745436045387173549682308082036116554954539205090105657603989733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51932960054745436045387173549682308082036116554954539205090105657603989733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259664800273727180226935867748411540410180582774772696025450528288019948665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51932960054745436045387173549682308082036116554954539205090105657603989733 + (230328294885121144399149020645576388536276498422649906265956167615227519 : Int) * 5) * (259664800273727180226935867748411540410180582774772696025450528288019948665 : Int) = (53084601529171041767382918652910190024717499047067788736419886495680127328 : Int) * 5 * 51932960054745436045387173549682308082036116554954539205090105657603989733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH3)) = N3.frac (53084601529171041767382918652910190024717499047067788736419886495680127328) (259664800273727180226935867748411540410180582774772696025450528288019948665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259664800273727180226935867748411540410180582774772696025450528288019948665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259664800273727180226935867748411540410180582774772696025450528288019948665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53084601529171041767382918652910190024717499047067788736419886495680127328 : Int) * 259664800273727180226935867748411540410180582774772696025450528288019948665 = (53084601529171041767382918652910190024717499047067788736419886495680127328 : Int) * 259664800273727180226935867748411540410180582774772696025450528288019948665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH3)) = q11EdgeS004G009082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 2 3 q11EdgeS004G009082F04LogH3 q11EdgeS004G009082F04LogH2 q11EdgeS004G009082F04LogH3_exact hBridge32
theorem q11EdgeS004G009082F04LogH1_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 1 5 = q11EdgeS004G009082F04LogH1 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH1 = N3.frac (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121) (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F04LogH2 = N3.frac (53084601529171041767382918652910190024717499047067788736419886495680127328) (259664800273727180226935867748411540410180582774772696025450528288019948665) := rfl
  have hInt19 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259664800273727180226935867748411540410180582774772696025450528288019948665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227717914972853570417681468852825863148413777034366238961733240479211818118335256726246308929741985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26583845480054012077929 : Int) * (53084601529171041767382918652910190024717499047067788736419886495680127328 : Int) * (227717914972853570417681468852825863148413777034366238961733240479211818118335256726246308929741985 : Int) = (1411192844421721896469357112335084244027191828205550582849010919644476411744147287199096578543712 : Int) * 876968748682160183797609 * 259664800273727180226935867748411540410180582774772696025450528288019948665 := rfl
  have hBridge23 : ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH2) = N3.frac (1411192844421721896469357112335084244027191828205550582849010919644476411744147287199096578543712) (227717914972853570417681468852825863148413777034366238961733240479211818118335256726246308929741985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227717914972853570417681468852825863148413777034366238961733240479211818118335256726246308929741985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227717914972853570417681468852825863148413777034366238961733240479211818118335256726246308929741985 + (1411192844421721896469357112335084244027191828205550582849010919644476411744147287199096578543712 : Int) * 3) * (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 : Int) = (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121 : Int) * 3 * 227717914972853570417681468852825863148413777034366238961733240479211818118335256726246308929741985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH2)) = N3.frac (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121) (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121 : Int) * 683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 = (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121 : Int) * 683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH2)) = q11EdgeS004G009082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 1 4 q11EdgeS004G009082F04LogH2 q11EdgeS004G009082F04LogH1 q11EdgeS004G009082F04LogH2_exact hBridge32
theorem q11EdgeS004G009082F04LogH0_exact : hsum (q11EdgeS004G009082F04LogY ^ 2) 0 6 = q11EdgeS004G009082F04LogH0 := by
  have hBridge1 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt2 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge6 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge8 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F04LogH0 = N3.frac (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668) (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F04LogH1 = N3.frac (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121) (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955) := rfl
  have hInt19 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26583845480054012077929 : Int) * (231951493506118736107089540189831115880495352518982890710280273238145247353567698587843598665373121 : Int) * (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) = (2055387554078137365782255163847887786065725510969018759279065287199964615241064246751310104293239022304173671135104648803 : Int) * 876968748682160183797609 * 683153744918560711253044406558477589445241331103098716885199721437635454355005770178738926789225955 := rfl
  have hBridge23 : ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH1) = N3.frac (2055387554078137365782255163847887786065725510969018759279065287199964615241064246751310104293239022304173671135104648803) (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 + (2055387554078137365782255163847887786065725510969018759279065287199964615241064246751310104293239022304173671135104648803 : Int) * 1) * (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) = (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668 : Int) * 1 * 199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH1)) = N3.frac (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668) (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668 : Int) * 199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 = (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668 : Int) * 199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F04LogY ^ 2) * q11EdgeS004G009082F04LogH1)) = q11EdgeS004G009082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 0 5 q11EdgeS004G009082F04LogH1 q11EdgeS004G009082F04LogH0 q11EdgeS004G009082F04LogH1_exact hBridge32
theorem q11EdgeS004G009082F04LogP0_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F04LogP0 := by
  have hBridge1 : q11EdgeS004G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082F04LogP1_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F04LogP1 := by
  have hBridge1 : q11EdgeS004G009082F04LogP1 = N3.frac (26583845480054012077929) (876968748682160183797609) := rfl
  have hBridge2 : q11EdgeS004G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt4 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge8 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge10 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26583845480054012077929 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 1 * 876968748682160183797609 := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogP0 * (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26583845480054012077929 : Int) * 876968748682160183797609 = (26583845480054012077929 : Int) * 876968748682160183797609 := rfl
  have hBridge19 : (q11EdgeS004G009082F04LogP0 * (q11EdgeS004G009082F04LogY ^ 2)) = q11EdgeS004G009082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 0 q11EdgeS004G009082F04LogP0 q11EdgeS004G009082F04LogP1 q11EdgeS004G009082F04LogP0_exact hBridge19
theorem q11EdgeS004G009082F04LogP2_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F04LogP2 := by
  have hBridge1 : q11EdgeS004G009082F04LogP2 = N3.frac (706700840507388127867439426126402208368929041) (769074186165153829106220616605851692441074116881) := rfl
  have hBridge2 : q11EdgeS004G009082F04LogP1 = N3.frac (26583845480054012077929) (876968748682160183797609) := rfl
  have hBridge3 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt4 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge8 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge10 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge9.trans hBridge8
  have hInt11 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769074186165153829106220616605851692441074116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26583845480054012077929 : Int) * (26583845480054012077929 : Int) * (769074186165153829106220616605851692441074116881 : Int) = (706700840507388127867439426126402208368929041 : Int) * 876968748682160183797609 * 876968748682160183797609 := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogP1 * (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (706700840507388127867439426126402208368929041) (769074186165153829106220616605851692441074116881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769074186165153829106220616605851692441074116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769074186165153829106220616605851692441074116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706700840507388127867439426126402208368929041 : Int) * 769074186165153829106220616605851692441074116881 = (706700840507388127867439426126402208368929041 : Int) * 769074186165153829106220616605851692441074116881 := rfl
  have hBridge19 : (q11EdgeS004G009082F04LogP1 * (q11EdgeS004G009082F04LogY ^ 2)) = q11EdgeS004G009082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 1 q11EdgeS004G009082F04LogP1 q11EdgeS004G009082F04LogP2 q11EdgeS004G009082F04LogP1_exact hBridge19
theorem q11EdgeS004G009082F04LogP3_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F04LogP3 := by
  have hBridge1 : q11EdgeS004G009082F04LogP3 = N3.frac (18786825944672701170484466474866776810475998733711404971344763236089) (674454026685005662927106149995874130935533981233175833832339034514337529) := rfl
  have hBridge2 : q11EdgeS004G009082F04LogP2 = N3.frac (706700840507388127867439426126402208368929041) (769074186165153829106220616605851692441074116881) := rfl
  have hBridge3 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt4 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge8 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge10 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge9.trans hBridge8
  have hInt11 : (769074186165153829106220616605851692441074116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674454026685005662927106149995874130935533981233175833832339034514337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (706700840507388127867439426126402208368929041 : Int) * (26583845480054012077929 : Int) * (674454026685005662927106149995874130935533981233175833832339034514337529 : Int) = (18786825944672701170484466474866776810475998733711404971344763236089 : Int) * 769074186165153829106220616605851692441074116881 * 876968748682160183797609 := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogP2 * (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (18786825944672701170484466474866776810475998733711404971344763236089) (674454026685005662927106149995874130935533981233175833832339034514337529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674454026685005662927106149995874130935533981233175833832339034514337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674454026685005662927106149995874130935533981233175833832339034514337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18786825944672701170484466474866776810475998733711404971344763236089 : Int) * 674454026685005662927106149995874130935533981233175833832339034514337529 = (18786825944672701170484466474866776810475998733711404971344763236089 : Int) * 674454026685005662927106149995874130935533981233175833832339034514337529 := rfl
  have hBridge19 : (q11EdgeS004G009082F04LogP2 * (q11EdgeS004G009082F04LogY ^ 2)) = q11EdgeS004G009082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 2 q11EdgeS004G009082F04LogP2 q11EdgeS004G009082F04LogP3 q11EdgeS004G009082F04LogP2_exact hBridge19
theorem q11EdgeS004G009082F04LogP4_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F04LogP4 := by
  have hBridge1 : q11EdgeS004G009082F04LogP4 = N3.frac (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681) (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161) := rfl
  have hBridge2 : q11EdgeS004G009082F04LogP3 = N3.frac (18786825944672701170484466474866776810475998733711404971344763236089) (674454026685005662927106149995874130935533981233175833832339034514337529) := rfl
  have hBridge3 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt4 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge8 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge10 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge9.trans hBridge8
  have hInt11 : (674454026685005662927106149995874130935533981233175833832339034514337529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18786825944672701170484466474866776810475998733711404971344763236089 : Int) * (26583845480054012077929 : Int) * (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 : Int) = (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681 : Int) * 674454026685005662927106149995874130935533981233175833832339034514337529 * 876968748682160183797609 := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogP3 * (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681) (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681 : Int) * 591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 = (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681 : Int) * 591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 := rfl
  have hBridge19 : (q11EdgeS004G009082F04LogP3 * (q11EdgeS004G009082F04LogY ^ 2)) = q11EdgeS004G009082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 3 q11EdgeS004G009082F04LogP3 q11EdgeS004G009082F04LogP4 q11EdgeS004G009082F04LogP3_exact hBridge19
theorem q11EdgeS004G009082F04LogP5_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F04LogP5 := by
  have hBridge1 : q11EdgeS004G009082F04LogP5 = N3.frac (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649) (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049) := rfl
  have hBridge2 : q11EdgeS004G009082F04LogP4 = N3.frac (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681) (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161) := rfl
  have hBridge3 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt4 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge8 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge10 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge9.trans hBridge8
  have hInt11 : (591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499426077973848832597336414486117834833265687854640136379122339400083086891553693293179681 : Int) * (26583845480054012077929 : Int) * (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 : Int) = (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649 : Int) * 591475103825593689396575243773573670515360459829522698601904520725225501606065601886354049168161 * 876968748682160183797609 := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogP4 * (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649) (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649 : Int) * 518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 = (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649 : Int) * 518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 := rfl
  have hBridge19 : (q11EdgeS004G009082F04LogP4 * (q11EdgeS004G009082F04LogY ^ 2)) = q11EdgeS004G009082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 4 q11EdgeS004G009082F04LogP4 q11EdgeS004G009082F04LogP5 q11EdgeS004G009082F04LogP4_exact hBridge19
theorem q11EdgeS004G009082F04LogP6_exact : (q11EdgeS004G009082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F04LogP6 := by
  have hBridge1 : q11EdgeS004G009082F04LogP6 = N3.frac (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921) (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841) := rfl
  have hBridge2 : q11EdgeS004G009082F04LogP5 = N3.frac (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649) (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049) := rfl
  have hBridge3 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hInt4 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge8 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge10 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge9.trans hBridge8
  have hInt11 : (518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13276665685566203886889276655846503136176750250697357183562681580498285024770778974427462454033730865574371360649 : Int) * (26583845480054012077929 : Int) * (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 : Int) = (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921 : Int) * 518705181678581673684192324349546582189383786479137131784851051841035862276756923855129240787045395670744672336430727049 * 876968748682160183797609 := rfl
  have hBridge15 : (q11EdgeS004G009082F04LogP5 * (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921) (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921 : Int) * 454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 = (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921 : Int) * 454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 := rfl
  have hBridge19 : (q11EdgeS004G009082F04LogP5 * (q11EdgeS004G009082F04LogY ^ 2)) = q11EdgeS004G009082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04LogY ^ 2) 5 q11EdgeS004G009082F04LogP5 q11EdgeS004G009082F04LogP6 q11EdgeS004G009082F04LogP5_exact hBridge19
def q11EdgeS004G009082F04LogPositive : QI := ⟨((4185933857609 : Rat) / 1099511627776), ((261620866139 : Rat) / 68719476736)⟩
theorem q11EdgeS004G009082F04LogPositive_exact : logPos q11EdgeS004G009082F04LogArgument q11EdgeS004G009082F04LogK = q11EdgeS004G009082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082F04LogArgument q11EdgeS004G009082F04LogK q11EdgeS004G009082F04LogDown q11EdgeS004G009082F04LogUp q11EdgeS004G009082F04LogY q11EdgeS004G009082F04LogH0 q11EdgeS004G009082F04LogP6 q11EdgeS004G009082F04LogPositive
    q11EdgeS004G009082F04LogDown_exact q11EdgeS004G009082F04LogUp_exact q11EdgeS004G009082F04LogY_exact q11EdgeS004G009082F04LogH0_exact q11EdgeS004G009082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04LogDown = N3.frac (386710281965) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G009082F04LogUp = N3.frac (773420563931) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082F04LogY = N3.frac (-163045531923) (936466095853) := rfl
  have hBridge7 : q11EdgeS004G009082F04LogH0 = N3.frac (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668) (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865) := rfl
  have hBridge8 : q11EdgeS004G009082F04LogP6 = N3.frac (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921) (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (386710281965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386710281964 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (936466095853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 936466095852 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-163045531923 : Int) * 1 < (0 : Int) * 936466095853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163045531922 rfl
  have hBridge16 : q11EdgeS004G009082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082F04LogY) = N3.frac (163045531923) (936466095853) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-163045531923) (936466095853))
  have hInt18 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-163045531923 : Int) * (201756882500332081734196300038423321928978483305436814496446720245998771591792479930976067807305716355540872520660934562668 : Int) * (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) = (-32895558226392854490493948038663235862158967238556720697439832895937643126588386311377295300225076788667722548498695883296499438050564 : Int) * 936466095853 * 199701494946253944368414044874575434142912757794467795737167654958798806976551415684224757703012477333236698849525829913865 := rfl
  have hBridge22 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0) = N3.frac (-32895558226392854490493948038663235862158967238556720697439832895937643126588386311377295300225076788667722548498695883296499438050564) (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32895558226392854490493948038663235862158967238556720697439832895937643126588386311377295300225076788667722548498695883296499438050564 : Int) * (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) = (-65791116452785708980987896077326471724317934477113441394879665791875286253176772622754590600450153577335445096997391766592998876101128 : Int) * 1 * 187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) = N3.frac (-65791116452785708980987896077326471724317934477113441394879665791875286253176772622754590600450153577335445096997391766592998876101128) (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (425987408647972676125474393297995514087351179138086231351378544332910349009403625564891706710509807313870191317943886301429868263160730850314036185726337373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163045531923 : Int) * (352944829075427330740886010502821944282588148473943127145856958973201526018886446932821306355863114838560731151536384085796559552015921 : Int) * (425987408647972676125474393297995514087351179138086231351378544332910349009403625564891706710509807313870191317943886301429868263160730850314036185726337373 : Int) = (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * 936466095853 * 454888234111618330857204133030358550901360006225560302897005156349803513861354722341716096569439576923645305281526973911732874340157065737825841 := rfl
  have hBridge32 : ((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) = N3.frac (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083) (425987408647972676125474393297995514087351179138086231351378544332910349009403625564891706710509807313870191317943886301429868263160730850314036185726337373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (936466095853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-163045531923 : Int) * (-163045531923 : Int) * (876968748682160183797609 : Int) = (26583845480054012077929 : Int) * 936466095853 * 936466095853 := rfl
  have hBridge37 : (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) = N3.frac (26583845480054012077929) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082F04LogY ^ 2) = (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogY) := pow_two q11EdgeS004G009082F04LogY
  have hBridge39 : (q11EdgeS004G009082F04LogY ^ 2) = N3.frac (26583845480054012077929) (876968748682160183797609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 876968748682160183797609 - (26583845480054012077929 : Int) * 1) * (876968748682160183797609 : Int) = (850384903202106171719680 : Int) * 1 * 876968748682160183797609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2)) = N3.frac (850384903202106171719680) (876968748682160183797609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (425987408647972676125474393297995514087351179138086231351378544332910349009403625564891706710509807313870191317943886301429868263160730850314036185726337373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (876968748682160183797609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (413074310587222250779671415003627003504951048346870648342388317075692333575102391911241865083694628465738038432618687974788128448684452989199810730875944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (850384903202106171719680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * 876968748682160183797609 * (413074310587222250779671415003627003504951048346870648342388317075692333575102391911241865083694628465738038432618687974788128448684452989199810730875944960 : Int) = (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * 425987408647972676125474393297995514087351179138086231351378544332910349009403625564891706710509807313870191317943886301429868263160730850314036185726337373 * (850384903202106171719680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))) = N3.frac (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083) (413074310587222250779671415003627003504951048346870648342388317075692333575102391911241865083694628465738038432618687974788128448684452989199810730875944960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (413074310587222250779671415003627003504951048346870648342388317075692333575102391911241865083694628465738038432618687974788128448684452989199810730875944960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * (206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 : Int) = (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * 1 * 413074310587222250779671415003627003504951048346870648342388317075692333575102391911241865083694628465738038432618687974788128448684452989199810730875944960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2)))) = N3.frac (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083) (206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G009082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G009082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((773420563931 : Int) * 549755813888 - (386710281965 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G009082F04LogUp - q11EdgeS004G009082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (773420563930 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (386710281965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (773420563930 : Int) = (1 : Int) * 1099511627776 * (386710281965 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082F04LogUp - q11EdgeS004G009082F04LogDown) / q11EdgeS004G009082F04LogDown) = N3.frac (1) (773420563930) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (64911677377992067979662650929141386265063736168793959025232449826180223847516090157480864513152013044615977467982936681752420184793271184017113114851934208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-65791116452785708980987896077326471724317934477113441394879665791875286253176772622754590600450153577335445096997391766592998876101128 : Int) * 206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 - (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * 187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845) * (64911677377992067979662650929141386265063736168793959025232449826180223847516090157480864513152013044615977467982936681752420184793271184017113114851934208 : Int) = (-22835825404314754892244010140721795838767105076774866576383697432249771483775231742109596122892368019401498456622567425209061645624151065602493178917898891 : Int) * 187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 * 206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) = N3.frac (-22835825404314754892244010140721795838767105076774866576383697432249771483775231742109596122892368019401498456622567425209061645624151065602493178917898891) (64911677377992067979662650929141386265063736168793959025232449826180223847516090157480864513152013044615977467982936681752420184793271184017113114851934208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (64911677377992067979662650929141386265063736168793959025232449826180223847516090157480864513152013044615977467982936681752420184793271184017113114851934208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30952299775119813909369779076166813976795070728680591118446564591493713306196255758991653687072760126407612546912639943004808514019618598946148450304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22835825404314754892244010140721795838767105076774866576383697432249771483775231742109596122892368019401498456622567425209061645624151065602493178917898891 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 64911677377992067979662650929141386265063736168793959025232449826180223847516090157480864513152013044615977467982936681752420184793271184017113114851934208) * (30952299775119813909369779076166813976795070728680591118446564591493713306196255758991653687072760126407612546912639943004808514019618598946148450304000000000000000000000 : Int) = (117838025834806993793374185344073296190991439267728290547102525889122641313499648808772288658775387822262062737453647634864834574129165090767780443558798351591839976042233 : Int) * 64911677377992067979662650929141386265063736168793959025232449826180223847516090157480864513152013044615977467982936681752420184793271184017113114851934208 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogK : Rat) * L2.lo)) = N3.frac (117838025834806993793374185344073296190991439267728290547102525889122641313499648808772288658775387822262062737453647634864834574129165090767780443558798351591839976042233) (30952299775119813909369779076166813976795070728680591118446564591493713306196255758991653687072760126407612546912639943004808514019618598946148450304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-65791116452785708980987896077326471724317934477113441394879665791875286253176772622754590600450153577335445096997391766592998876101128 : Int) * 206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 + (57546077396075365429179809266741968598111653295069757870746268681456830712024665284297361741899442288628768682342046061956732121321782426409746083 : Int) * 187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845) * (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 : Int) = (-799253887885002718514882315483307050488525368528663957681894736972324090940082835309293228046690922357264715631956948870792144233797180627008047881112047359 : Int) * 187013679308326041350190556493105601872756027541370651675924069963377714339845243163526069527104982705201828247557350659716875823701845 * 206537155293611125389835707501813501752475524173435324171194158537846166787551195955620932541847314232869019216309343987394064224342226494599905365437972480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) = N3.frac (-799253887885002718514882315483307050488525368528663957681894736972324090940082835309293228046690922357264715631956948870792144233797180627008047881112047359) (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773420563930 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-799253887885002718514882315483307050488525368528663957681894736972324090940082835309293228046690922357264715631956948870792144233797180627008047881112047359 : Int) * 773420563930 + (1 : Int) * 2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280) * (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 : Int) = (-799253887882065236872701223833097360436846542436712840912332909366519102703019801889280005467167221150728164916427851869090959089228904489747823932568555263 : Int) * 2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 * 773420563930 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogUp - q11EdgeS004G009082F04LogDown) / q11EdgeS004G009082F04LogDown)) = N3.frac (-799253887882065236872701223833097360436846542436712840912332909366519102703019801889280005467167221150728164916427851869090959089228904489747823932568555263) (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (216666098425838697365588453533167697837565495100764137829125952140455993143373790312941575809509320884853287828388479601033659598137330192623039152128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-799253887882065236872701223833097360436846542436712840912332909366519102703019801889280005467167221150728164916427851869090959089228904489747823932568555263 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280) * (216666098425838697365588453533167697837565495100764137829125952140455993143373790312941575809509320884853287828388479601033659598137330192623039152128000000000000000000000 : Int) = (824866180964665571884264914258559596259048848291144311865526233523135759571123758888202524235585051797822360172490849716083294702914928293675572949917052335067477930489649 : Int) * 2271908708229722379288192782519948519277230765907788565883135743916307834663063155511830257960320456561559211379402783861334706467764491440598959019817697280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogUp - q11EdgeS004G009082F04LogDown) / q11EdgeS004G009082F04LogDown)) + ((q11EdgeS004G009082F04LogK : Rat) * L2.hi)) = N3.frac (824866180964665571884264914258559596259048848291144311865526233523135759571123758888202524235585051797822360172490849716083294702914928293675572949917052335067477930489649) (216666098425838697365588453533167697837565495100764137829125952140455993143373790312941575809509320884853287828388479601033659598137330192623039152128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30952299775119813909369779076166813976795070728680591118446564591493713306196255758991653687072760126407612546912639943004808514019618598946148450304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4185933857609 : Int) * 30952299775119813909369779076166813976795070728680591118446564591493713306196255758991653687072760126407612546912639943004808514019618598946148450304000000000000000000000 ≤ (117838025834806993793374185344073296190991439267728290547102525889122641313499648808772288658775387822262062737453647634864834574129165090767780443558798351591839976042233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513186723525092776908666537889350779032829885119880705550475824599313269643344968403560224512311267238232614790754415213006032382020478113721162153532817104447951863808 rfl
  have hInt115 : (117838025834806993793374185344073296190991439267728290547102525889122641313499648808772288658775387822262062737453647634864834574129165090767780443558798351591839976042233 : Int) * 1099511627776 < ((4185933857609 : Int)+1) * 30952299775119813909369779076166813976795070728680591118446564591493713306196255758991653687072760126407612546912639943004808514019618598946148450304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29439113051594721132461112538277463197762240843560710412896088766894400036552910790588093462560448859169379932121885527791802481637598120832427288150467182895552048136191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogK : Rat) * L2.lo))) = N3.frac (4185933857609) 1099511627776 := root129_rdn_cert (4185933857609 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (216666098425838697365588453533167697837565495100764137829125952140455993143373790312941575809509320884853287828388479601033659598137330192623039152128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4185933858224 : Int)-1) * 216666098425838697365588453533167697837565495100764137829125952140455993143373790312941575809509320884853287828388479601033659598137330192623039152128000000000000000000000 < (824866180964665571884264914258559596259048848291144311865526233523135759571123758888202524235585051797822360172490849716083294702914928293675572949917052335067477930489649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36783583739914106761316315816972501495326686400795892735897776694572089008392428335414341902463044552652782956372345482880862818481329505586656361280426151629752708890623 rfl
  have hInt119 : (824866180964665571884264914258559596259048848291144311865526233523135759571123758888202524235585051797822360172490849716083294702914928293675572949917052335067477930489649 : Int) * 1099511627776 ≤ (4185933858224 : Int) * 216666098425838697365588453533167697837565495100764137829125952140455993143373790312941575809509320884853287828388479601033659598137330192623039152128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179882514685924590604272137716195196342238808699968245093228175445883904134981361977527233907046276332200504872016134118152796779656000687036382790847573848370247291109376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogUp - q11EdgeS004G009082F04LogDown) / q11EdgeS004G009082F04LogDown)) + ((q11EdgeS004G009082F04LogK : Rat) * L2.hi))) = N3.frac (4185933858224) 1099511627776 := root129_rup_cert (4185933858224 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082F04LogPositive.lo = N3.frac (4185933857609) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G009082F04LogPositive.hi = N3.frac (261620866139) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4185933857609 : Int) * 1099511627776 = (4185933857609 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogK : Rat) * L2.lo))) = q11EdgeS004G009082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4185933858224 : Int) * 68719476736 = (261620866139 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082F04LogY * q11EdgeS004G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F04LogY) * q11EdgeS004G009082F04LogP6) / ((1 : Rat) - (q11EdgeS004G009082F04LogY ^ 2))))) + ((q11EdgeS004G009082F04LogUp - q11EdgeS004G009082F04LogDown) / q11EdgeS004G009082F04LogDown)) + ((q11EdgeS004G009082F04LogK : Rat) * L2.hi))) = q11EdgeS004G009082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082F04LogValue : QI := ⟨((4185933857609 : Rat) / 1099511627776), ((261620866139 : Rat) / 68719476736)⟩
theorem q11EdgeS004G009082F04LogValue_exact : logI q11EdgeS004G009082F04LogArgument = q11EdgeS004G009082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082F04LogArgument q11EdgeS004G009082F04LogK q11EdgeS004G009082F04LogPositive q11EdgeS004G009082F04LogValue q11EdgeS004G009082F04LogK_exact q11EdgeS004G009082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04LogArgument = N3.frac (331411157961768628972637374482131398013561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (331411157961768628972637374482131398013561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331411157961768628972637374482131398013560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F04LogPositive.lo = N3.frac (4185933857609) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082F04LogPositive.hi = N3.frac (261620866139) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G009082F04LogValue.lo = N3.frac (4185933857609) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082F04LogValue.hi = N3.frac (261620866139) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4185933857609 : Int) * 1099511627776 = (4185933857609 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082F04LogPositive.lo = q11EdgeS004G009082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261620866139 : Int) * 68719476736 = (261620866139 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G009082F04LogPositive.hi = q11EdgeS004G009082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082F04AtanMagnitude : Rat := ((572945791916258407669 : Rat) / 56073857431250000000)
def q11EdgeS004G009082F04AtanReduced : Rat := ((56073857431250000000 : Rat) / 572945791916258407669)
def q11EdgeS004G009082F04AtanRatio : Rat := ((56073857431250000000 : Rat) / 572945791916258407669)
def q11EdgeS004G009082F04AtanDown : Rat := ((53804268335 : Rat) / 549755813888)
def q11EdgeS004G009082F04AtanUp : Rat := ((107608536671 : Rat) / 1099511627776)
def q11EdgeS004G009082F04AtanIndex : Nat := 0
theorem q11EdgeS004G009082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082F04AtanArgument = q11EdgeS004G009082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082F04AtanArgument = N3.frac (572945791916258407669) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (572945791916258407669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572945791916258407669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082F04AtanMagnitude = N3.frac (572945791916258407669) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (572945791916258407669 : Int) * 56073857431250000000 = (572945791916258407669 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082F04AtanArgument = q11EdgeS004G009082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082F04AtanMagnitude = q11EdgeS004G009082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G009082F04AtanMagnitude = N3.frac (572945791916258407669) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (572945791916258407669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516871934485008407668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (572945791916258407669 : Int) = (56073857431250000000 : Int) * 1 * (572945791916258407669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082F04AtanMagnitude) = N3.frac (56073857431250000000) (572945791916258407669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082F04AtanReduced = N3.frac (56073857431250000000) (572945791916258407669) := rfl
  have hInt14 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 572945791916258407669 = (56073857431250000000 : Int) * 572945791916258407669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082F04AtanMagnitude) = q11EdgeS004G009082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082F04AtanIndex_exact : atIdx q11EdgeS004G009082F04AtanReduced = q11EdgeS004G009082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G009082F04AtanReduced = N3.frac (56073857431250000000) (572945791916258407669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (572945791916258407669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572945791916258407668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (56073857431250000000 : Int) * 8 < (1 : Int) * 572945791916258407669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124354932466258407668 rfl
  have hBridge13 : q11EdgeS004G009082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G009082F04AtanIndex]
theorem q11EdgeS004G009082F04AtanRatio_exact : (q11EdgeS004G009082F04AtanReduced - (q11EdgeS004G009082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082F04AtanReduced * ((q11EdgeS004G009082F04AtanIndex : Rat) / 4)) = q11EdgeS004G009082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G009082F04AtanReduced = N3.frac (56073857431250000000) (572945791916258407669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G009082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G009082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G009082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 1 - (0 : Int) * 572945791916258407669) * (572945791916258407669 : Int) = (56073857431250000000 : Int) * 572945791916258407669 * 1 := rfl
  have hBridge16 : (q11EdgeS004G009082F04AtanReduced - ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (56073857431250000000) (572945791916258407669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 572945791916258407669 * 1 := rfl
  have hBridge22 : (q11EdgeS004G009082F04AtanReduced * ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082F04AtanReduced * ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (56073857431250000000 : Int) * 1 * (572945791916258407669 : Int) = (56073857431250000000 : Int) * 572945791916258407669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F04AtanReduced - ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F04AtanReduced * ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (56073857431250000000) (572945791916258407669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082F04AtanRatio = N3.frac (56073857431250000000) (572945791916258407669) := rfl
  have hInt35 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (572945791916258407669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (56073857431250000000 : Int) * 572945791916258407669 = (56073857431250000000 : Int) * 572945791916258407669 := rfl
  have hBridge38 : ((q11EdgeS004G009082F04AtanReduced - ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F04AtanReduced * ((q11EdgeS004G009082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082F04AtanDown_exact : rdn q11EdgeS004G009082F04AtanRatio = q11EdgeS004G009082F04AtanDown := by
  have hBridge1 : q11EdgeS004G009082F04AtanRatio = N3.frac (56073857431250000000) (572945791916258407669) := rfl
  have hInt2 : 0 < (572945791916258407669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107608536670 : Int) * 572945791916258407669 ≤ (56073857431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570159079554604277770 rfl
  have hInt4 : (56073857431250000000 : Int) * 1099511627776 < ((107608536670 : Int)+1) * 572945791916258407669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2786712361654129898 rfl
  have hBridge5 : (rdn q11EdgeS004G009082F04AtanRatio) = N3.frac (107608536670) 1099511627776 := root129_rdn_cert (107608536670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107608536670 : Int) * 549755813888 = (53804268335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082F04AtanRatio) = q11EdgeS004G009082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082F04AtanUp_exact : rup q11EdgeS004G009082F04AtanRatio = q11EdgeS004G009082F04AtanUp := by
  have hBridge1 : q11EdgeS004G009082F04AtanRatio = N3.frac (56073857431250000000) (572945791916258407669) := rfl
  have hInt2 : 0 < (572945791916258407669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107608536671 : Int)-1) * 572945791916258407669 < (56073857431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570159079554604277769 rfl
  have hInt4 : (56073857431250000000 : Int) * 1099511627776 ≤ (107608536671 : Int) * 572945791916258407669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2786712361654129899 rfl
  have hBridge5 : (rup q11EdgeS004G009082F04AtanRatio) = N3.frac (107608536671) 1099511627776 := root129_rup_cert (107608536671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F04AtanUp = N3.frac (107608536671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107608536671 : Int) * 1099511627776 = (107608536671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082F04AtanRatio) = q11EdgeS004G009082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082F04AtanH0 : Rat := ((1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G009082F04AtanH1 : Rat := ((1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G009082F04AtanH2 : Rat := ((19001714901583079377075636041051501767598851257254351436397188792048089637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G009082F04AtanH3 : Rat := ((8976199767735572938485034471500380515759436138239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G009082F04AtanH4 : Rat := ((3298491910320648077391959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G009082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F04AtanP1 : Rat := ((2894899291064683672225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G009082F04AtanP2 : Rat := ((8380441905406808114731041762402511236450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G009082F04AtanP3 : Rat := ((24260535330770935635217927885047153134412478034342326699896390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G009082F04AtanP4 : Rat := ((70231806529898492569137633222097141724139187895186393311943842347471510947648062890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G009082F04AtanP5 : Rat := ((203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G009082F04AtanP6 : Rat := ((588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G009082F04AtanH6_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 6 0 = q11EdgeS004G009082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082F04AtanH5_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 5 1 = q11EdgeS004G009082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2894899291064683672225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH6)) = q11EdgeS004G009082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F04AtanDown ^ 2) 5 0 q11EdgeS004G009082F04AtanH6 q11EdgeS004G009082F04AtanH5 q11EdgeS004G009082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93501d30e30265f5 : q11EdgeS004G009082F04AtanH4 = N3.frac (3298491910320648077391959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanH4_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 4 2 = q11EdgeS004G009082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH4 = N3.frac (3298491910320648077391959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_93501d30e30265f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2894899291064683672225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2894899291064683672225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH5) = N3.frac (-2894899291064683672225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2894899291064683672225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298491910320648077391959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH5)) = N3.frac (3298491910320648077391959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298491910320648077391959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298491910320648077391959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH5)) = q11EdgeS004G009082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F04AtanDown ^ 2) 4 1 q11EdgeS004G009082F04AtanH5 q11EdgeS004G009082F04AtanH4 q11EdgeS004G009082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fd2635faf51f4d98 : q11EdgeS004G009082F04AtanH3 = N3.frac (8976199767735572938485034471500380515759436138239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanH3_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 3 3 = q11EdgeS004G009082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH3 = N3.frac (8976199767735572938485034471500380515759436138239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd2635faf51f4d98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F04AtanH4 = N3.frac (3298491910320648077391959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_93501d30e30265f5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2894899291064683672225 : Int) * (3298491910320648077391959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9548801892769838271466490133088666908806638775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH4) = N3.frac (-9548801892769838271466490133088666908806638775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9548801892769838271466490133088666908806638775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8976199767735572938485034471500380515759436138239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH4)) = N3.frac (8976199767735572938485034471500380515759436138239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8976199767735572938485034471500380515759436138239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8976199767735572938485034471500380515759436138239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH4)) = q11EdgeS004G009082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F04AtanDown ^ 2) 3 2 q11EdgeS004G009082F04AtanH4 q11EdgeS004G009082F04AtanH3 q11EdgeS004G009082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5208f4a7b5be97c0 : q11EdgeS004G009082F04AtanH2 = N3.frac (19001714901583079377075636041051501767598851257254351436397188792048089637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanH2_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 2 4 = q11EdgeS004G009082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH2 = N3.frac (19001714901583079377075636041051501767598851257254351436397188792048089637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5208f4a7b5be97c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F04AtanH3 = N3.frac (8976199767735572938485034471500380515759436138239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd2635faf51f4d98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2894899291064683672225 : Int) * (8976199767735572938485034471500380515759436138239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-25985194344072688338701441836082557319124562720392018902665671264711775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH3) = N3.frac (-25985194344072688338701441836082557319124562720392018902665671264711775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-25985194344072688338701441836082557319124562720392018902665671264711775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19001714901583079377075636041051501767598851257254351436397188792048089637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH3)) = N3.frac (19001714901583079377075636041051501767598851257254351436397188792048089637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19001714901583079377075636041051501767598851257254351436397188792048089637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19001714901583079377075636041051501767598851257254351436397188792048089637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH3)) = q11EdgeS004G009082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F04AtanDown ^ 2) 2 3 q11EdgeS004G009082F04AtanH3 q11EdgeS004G009082F04AtanH2 q11EdgeS004G009082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb15178956765ae7 : q11EdgeS004G009082F04AtanH1 = N3.frac (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanH1_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 1 5 = q11EdgeS004G009082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH1 = N3.frac (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb15178956765ae7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F04AtanH2 = N3.frac (19001714901583079377075636041051501767598851257254351436397188792048089637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5208f4a7b5be97c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2894899291064683672225 : Int) * (19001714901583079377075636041051501767598851257254351436397188792048089637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-11001610199521218392939975693729391396443986652343890559980364610052006964558405936703425446465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH2) = N3.frac (-11001610199521218392939975693729391396443986652343890559980364610052006964558405936703425446465) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-11001610199521218392939975693729391396443986652343890559980364610052006964558405936703425446465 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH2)) = N3.frac (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH2)) = q11EdgeS004G009082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F04AtanDown ^ 2) 1 4 q11EdgeS004G009082F04AtanH2 q11EdgeS004G009082F04AtanH1 q11EdgeS004G009082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f3923691cceeef4 : q11EdgeS004G009082F04AtanH0 = N3.frac (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanH0_exact : hsum (-q11EdgeS004G009082F04AtanDown ^ 2) 0 6 = q11EdgeS004G009082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge8 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (-2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F04AtanH0 = N3.frac (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f3923691cceeef4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F04AtanH1 = N3.frac (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb15178956765ae7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2894899291064683672225 : Int) * (1916392941744737488768192891982702399514590172192917007321920461198279073720316465373078770187711 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-5547764568458204192114282185694116168649369786016766109521402305049530129102751182242753343873019300322829000047026975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH1) = N3.frac (-5547764568458204192114282185694116168649369786016766109521402305049530129102751182242753343873019300322829000047026975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-5547764568458204192114282185694116168649369786016766109521402305049530129102751182242753343873019300322829000047026975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH1)) = N3.frac (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F04AtanDown ^ 2)) * q11EdgeS004G009082F04AtanH1)) = q11EdgeS004G009082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F04AtanDown ^ 2) 0 5 q11EdgeS004G009082F04AtanH1 q11EdgeS004G009082F04AtanH0 q11EdgeS004G009082F04AtanH1_exact hBridge33
theorem q11EdgeS004G009082F04AtanP0_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8c9bdac9da57e49a : q11EdgeS004G009082F04AtanP1 = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanP1_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP1 = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c9bdac9da57e49a
  have hBridge2 : q11EdgeS004G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge10 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2894899291064683672225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04AtanP0 * (q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2894899291064683672225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2894899291064683672225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F04AtanP0 * (q11EdgeS004G009082F04AtanDown ^ 2)) = q11EdgeS004G009082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04AtanDown ^ 2) 0 q11EdgeS004G009082F04AtanP0 q11EdgeS004G009082F04AtanP1 q11EdgeS004G009082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d52721110ea1ccd4 : q11EdgeS004G009082F04AtanP2 = N3.frac (8380441905406808114731041762402511236450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanP2_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP2 = N3.frac (8380441905406808114731041762402511236450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d52721110ea1ccd4
  have hBridge2 : q11EdgeS004G009082F04AtanP1 = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8c9bdac9da57e49a
  have hBridge3 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge10 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2894899291064683672225 : Int) * (2894899291064683672225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8380441905406808114731041762402511236450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04AtanP1 * (q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (8380441905406808114731041762402511236450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8380441905406808114731041762402511236450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8380441905406808114731041762402511236450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F04AtanP1 * (q11EdgeS004G009082F04AtanDown ^ 2)) = q11EdgeS004G009082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04AtanDown ^ 2) 1 q11EdgeS004G009082F04AtanP1 q11EdgeS004G009082F04AtanP2 q11EdgeS004G009082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_636e0f11e0ef7fa6 : q11EdgeS004G009082F04AtanP3 = N3.frac (24260535330770935635217927885047153134412478034342326699896390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanP3_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP3 = N3.frac (24260535330770935635217927885047153134412478034342326699896390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_636e0f11e0ef7fa6
  have hBridge2 : q11EdgeS004G009082F04AtanP2 = N3.frac (8380441905406808114731041762402511236450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d52721110ea1ccd4
  have hBridge3 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge10 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8380441905406808114731041762402511236450625 : Int) * (2894899291064683672225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (24260535330770935635217927885047153134412478034342326699896390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04AtanP2 * (q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (24260535330770935635217927885047153134412478034342326699896390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24260535330770935635217927885047153134412478034342326699896390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (24260535330770935635217927885047153134412478034342326699896390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F04AtanP2 * (q11EdgeS004G009082F04AtanDown ^ 2)) = q11EdgeS004G009082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04AtanDown ^ 2) 2 q11EdgeS004G009082F04AtanP2 q11EdgeS004G009082F04AtanP3 q11EdgeS004G009082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59913481147f7e83 : q11EdgeS004G009082F04AtanP4 = N3.frac (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanP4_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP4 = N3.frac (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59913481147f7e83
  have hBridge2 : q11EdgeS004G009082F04AtanP3 = N3.frac (24260535330770935635217927885047153134412478034342326699896390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_636e0f11e0ef7fa6
  have hBridge3 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge10 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24260535330770935635217927885047153134412478034342326699896390625 : Int) * (2894899291064683672225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04AtanP3 * (q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F04AtanP3 * (q11EdgeS004G009082F04AtanDown ^ 2)) = q11EdgeS004G009082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04AtanDown ^ 2) 3 q11EdgeS004G009082F04AtanP3 q11EdgeS004G009082F04AtanP4 q11EdgeS004G009082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d0b3cd22e10b9ff : q11EdgeS004G009082F04AtanP5 = N3.frac (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanP5_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP5 = N3.frac (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d0b3cd22e10b9ff
  have hBridge2 : q11EdgeS004G009082F04AtanP4 = N3.frac (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59913481147f7e83
  have hBridge3 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge10 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70231806529898492569137633222097141724139187895186393311943842347471510947648062890625 : Int) * (2894899291064683672225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04AtanP4 * (q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F04AtanP4 * (q11EdgeS004G009082F04AtanDown ^ 2)) = q11EdgeS004G009082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04AtanDown ^ 2) 4 q11EdgeS004G009082F04AtanP4 q11EdgeS004G009082F04AtanP5 q11EdgeS004G009082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b26b5010f727e301 : q11EdgeS004G009082F04AtanP6 = N3.frac (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanP6_exact : (q11EdgeS004G009082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G009082F04AtanP6 = N3.frac (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b26b5010f727e301
  have hBridge2 : q11EdgeS004G009082F04AtanP5 = N3.frac (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d0b3cd22e10b9ff
  have hBridge3 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53804268335 : Int) * (53804268335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2894899291064683672225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F04AtanDown ^ 2) = (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanDown) := pow_two q11EdgeS004G009082F04AtanDown
  have hBridge10 : (q11EdgeS004G009082F04AtanDown ^ 2) = N3.frac (2894899291064683672225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203314006933595167593714871651930757928587454765484462911683295363780760361056037151256889481548373525390625 : Int) * (2894899291064683672225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F04AtanP5 * (q11EdgeS004G009082F04AtanDown ^ 2)) = N3.frac (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F04AtanP5 * (q11EdgeS004G009082F04AtanDown ^ 2)) = q11EdgeS004G009082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F04AtanDown ^ 2) 5 q11EdgeS004G009082F04AtanP5 q11EdgeS004G009082F04AtanP6 q11EdgeS004G009082F04AtanP5_exact hBridge19
def q11EdgeS004G009082F04AtanSeries : QI := ⟨((368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Rat) / (9009 * 2 ^ 507)), ((368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G009082F04AtanShifted : QI := ⟨((368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Rat) / (9009 * 2 ^ 507)), ((368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G009082F04AtanPositive : QI := ⟨((530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G009082F04AtanValue : QI := ⟨((1619841901575 : Rat) / 1099511627776), ((1619841901577 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e3f8581e6e5a1fa7 : q11EdgeS004G009082F04AtanSeries.lo = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2427f563637ff1e : q11EdgeS004G009082F04AtanSeries.hi = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanSeries_exact : atser q11EdgeS004G009082F04AtanRatio = q11EdgeS004G009082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082F04AtanRatio q11EdgeS004G009082F04AtanDown q11EdgeS004G009082F04AtanUp q11EdgeS004G009082F04AtanH0 q11EdgeS004G009082F04AtanP6 q11EdgeS004G009082F04AtanSeries
    q11EdgeS004G009082F04AtanDown_exact q11EdgeS004G009082F04AtanUp_exact q11EdgeS004G009082F04AtanH0_exact q11EdgeS004G009082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04AtanDown = N3.frac (53804268335) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G009082F04AtanUp = N3.frac (107608536671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082F04AtanH0 = N3.frac (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f3923691cceeef4
  have hBridge7 : q11EdgeS004G009082F04AtanP6 = N3.frac (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b26b5010f727e301
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53804268335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53804268335 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (53804268335 : Int) * (1742010014254029737830885704335875443314247226337666724507321306760056721880341533855202783592782759200732735626040876257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (93727574249180990869322675286802915319216839494401299763192436260980941323870361648990817604265018945397914236242117519810158422095 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanH0) = N3.frac (93727574249180990869322675286802915319216839494401299763192436260980941323870361648990817604265018945397914236242117519810158422095) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53804268335 : Int) * (588573574535584831331315405162806144636601884866344113835845378607462001648980682800399050480949067486854015989145109902587890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) = N3.frac (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) / (13 : Rat)) = N3.frac (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((93727574249180990869322675286802915319216839494401299763192436260980941323870361648990817604265018945397914236242117519810158422095 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanH0) - ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) / (13 : Rat))) = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((93727574249180990869322675286802915319216839494401299763192436260980941323870361648990817604265018945397914236242117519810158422095 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (31667770539202729271105809347898866167614548875915554311271610892165554170037969136624189757156194432530717561252343940451904578109130859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (368256474688988904255202163098969680873142922400446693602579844049246687116785040009789182345797161971731073949843825081466233359380475915704147436272462715 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanH0) + ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) / (13 : Rat))) = N3.frac (368256474688988904255202163098969680873142922400446693602579844049246687116785040009789182345797161971731073949843825081466233359380475915704147436272462715) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((107608536671 : Int) * 549755813888 - (53804268335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G009082F04AtanUp - q11EdgeS004G009082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((368256474688988904255202163098969680873142922400446693602579844049246687116785040009789182345797161971731073949843825081466233359380475915704147436272462715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanH0) + ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F04AtanUp - q11EdgeS004G009082F04AtanDown)) = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082F04AtanSeries.lo = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3f8581e6e5a1fa7
  have hBridge52 : q11EdgeS004G009082F04AtanSeries.hi = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2427f563637ff1e
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanH0) - ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) / (13 : Rat))) = q11EdgeS004G009082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanH0) + ((q11EdgeS004G009082F04AtanDown * q11EdgeS004G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F04AtanUp - q11EdgeS004G009082F04AtanDown)) = q11EdgeS004G009082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_56b21f2649ed0717 : q11EdgeS004G009082F04AtanShifted.lo = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a39b63bc170cd7e3 : q11EdgeS004G009082F04AtanShifted.hi = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanShifted_exact : atanS q11EdgeS004G009082F04AtanReduced = q11EdgeS004G009082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082F04AtanReduced q11EdgeS004G009082F04AtanRatio q11EdgeS004G009082F04AtanIndex q11EdgeS004G009082F04AtanSeries q11EdgeS004G009082F04AtanShifted
    q11EdgeS004G009082F04AtanIndex_exact q11EdgeS004G009082F04AtanRatio_exact q11EdgeS004G009082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04AtanSeries.lo = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3f8581e6e5a1fa7
  have hBridge5 : q11EdgeS004G009082F04AtanSeries.hi = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2427f563637ff1e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G009082F04AtanSeries.lo) = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G009082F04AtanSeries.hi) = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G009082F04AtanShifted.lo = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56b21f2649ed0717
  have hBridge17 : q11EdgeS004G009082F04AtanShifted.hi = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a39b63bc170cd7e3
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G009082F04AtanSeries.lo) = q11EdgeS004G009082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G009082F04AtanSeries.hi) = q11EdgeS004G009082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G009082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_94961bd90e25c124 : q11EdgeS004G009082F04AtanPositive.lo = N3.frac (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6445d07a860b2fc : q11EdgeS004G009082F04AtanPositive.hi = N3.frac (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F04AtanPositive_exact : atanP q11EdgeS004G009082F04AtanMagnitude = q11EdgeS004G009082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082F04AtanMagnitude q11EdgeS004G009082F04AtanReduced q11EdgeS004G009082F04AtanShifted q11EdgeS004G009082F04AtanPositive
    q11EdgeS004G009082F04AtanReduced_exact q11EdgeS004G009082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04AtanMagnitude = N3.frac (572945791916258407669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (572945791916258407669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516871934485008407668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082F04AtanShifted.lo = N3.frac (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56b21f2649ed0717
  have hBridge24 : q11EdgeS004G009082F04AtanShifted.hi = N3.frac (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a39b63bc170cd7e3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (368256474692421989300343370864169486713378107367303275715283545843447144276119143280666534454154564032583002559240661119365739251185296571575083491243699067 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F04AtanShifted.hi) = N3.frac (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (368256474688945012725234828116199928221386734571938379837837825090971264664088498551709509720573800844727655464360337506926337610679009575958888180901368965 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F04AtanShifted.lo) = N3.frac (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082F04AtanPositive.lo = N3.frac (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94961bd90e25c124
  have hBridge46 : q11EdgeS004G009082F04AtanPositive.hi = N3.frac (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6445d07a860b2fc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F04AtanShifted.hi) = q11EdgeS004G009082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F04AtanShifted.lo) = q11EdgeS004G009082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082F04AtanValue_exact : atanI q11EdgeS004G009082F04AtanArgument = q11EdgeS004G009082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082F04AtanArgument q11EdgeS004G009082F04AtanMagnitude q11EdgeS004G009082F04AtanPositive q11EdgeS004G009082F04AtanValue
    q11EdgeS004G009082F04AtanMagnitude_exact q11EdgeS004G009082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04AtanArgument = N3.frac (572945791916258407669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (572945791916258407669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572945791916258407669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F04AtanPositive.lo = N3.frac (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94961bd90e25c124
  have hBridge10 : q11EdgeS004G009082F04AtanPositive.hi = N3.frac (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6445d07a860b2fc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619841901575 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 339374138911830395009877286661639189527227976340565977954123162558620970217319608332288765092425994242394791935060470523795634159066313689469784815791185742201263275114496 rfl
  have hInt13 : (530343533305498621442102107798516513658576649951865188894652245501016888350979278544152888122274074358749987115498517136540693274164783463730190480735943473218168206351221 : Int) * 1099511627776 < ((1619841901575 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20610919517568312350337874211405741653432768200473703301430694071970696919029428105008357243561195110294882592590758476717528245985950788282128087684014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS004G009082F04AtanPositive.lo) = N3.frac (1619841901575) 1099511627776 := root129_rdn_cert (1619841901575 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619841901577 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343976501383572007542888115831131047939398025578549668881097329798004917533736561854253344757608122112837549376429842001261744627344634261932096627230527210190240871350271 rfl
  have hInt17 : (530343533305830211769744751477119954652881175462819625575000674875317763142376547484837300995688970327131783996450334531328834338654301414802721208069425668676690954462347 : Int) * 1099511627776 ≤ (1619841901577 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16008557045826699817327045041913883241262718962490012374456526832586749602612474583043777578379067239852125151221386999251417777707630215819816276244672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS004G009082F04AtanPositive.hi) = N3.frac (1619841901577) 1099511627776 := root129_rup_cert (1619841901577 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082F04AtanValue.lo = N3.frac (1619841901575) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082F04AtanValue.hi = N3.frac (1619841901577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619841901575 : Int) * 1099511627776 = (1619841901575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082F04AtanPositive.lo) = q11EdgeS004G009082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619841901577 : Int) * 1099511627776 = (1619841901577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082F04AtanPositive.hi) = q11EdgeS004G009082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082F04 : EV := ⟨⟨((7692649589325 : Rat) / 1099511627776), ((7692649591381 : Rat) / 1099511627776)⟩, ⟨((4185933857609 : Rat) / 2199023255552), ((261620866139 : Rat) / 137438953472)⟩, ⟨((1619841901575 : Rat) / 1099511627776), ((1619841901577 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082F04AtU_exact : edge q11EdgeS004G009082F04U q11EdgeS004G009082Y = q11EdgeS004G009082F04 := by
  refine q11Edge082_exact q11EdgeS004G009082F04U q11EdgeS004G009082Y q11EdgeS004G009082F04LogArgument q11EdgeS004G009082F04AtanArgument q11EdgeS004G009082F04LogValue q11EdgeS004G009082F04AtanValue q11EdgeS004G009082F04
    q11EdgeS004G009082F04LogArgument_exact q11EdgeS004G009082F04AtanArgument_exact q11EdgeS004G009082F04LogValue_exact q11EdgeS004G009082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F04U = N3.frac (572945791916258407669) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (572945791916258407669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572945791916258407669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082F04LogValue.lo = N3.frac (4185933857609) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082F04LogValue.hi = N3.frac (261620866139) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4185933857609 : Int) * (2199023255552 : Int) = (4185933857609 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) = N3.frac (4185933857609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (261620866139 : Int) * (137438953472 : Int) = (261620866139 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) = N3.frac (261620866139) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082F04AtanValue.lo = N3.frac (1619841901575) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082F04AtanValue.hi = N3.frac (1619841901577) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4185933857609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1986910602057 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) - (1 : Rat)) = N3.frac (1986910602057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (572945791916258407669 : Int) * (1986910602057 : Int) * (188675475892308917235545538560000 : Int) = (1138392068362357636508400935975133 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) - (1 : Rat))) = N3.frac (1138392068362357636508400935975133) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1619841901575 : Int) * (1179221724326930732722159616 : Int) = (1135384798126018060365234375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.lo) = N3.frac (1135384798126018060365234375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1138392068362357636508400935975133 : Int) * 1179221724326930732722159616 + (1135384798126018060365234375 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (1320053636062520526166838435975133 : Int) * 188675475892308917235545538560000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.lo)) = N3.frac (1320053636062520526166838435975133) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((261620866139 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (124181912667 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) - (1 : Rat)) = N3.frac (124181912667) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11792217243269307327221596160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (572945791916258407669 : Int) * (124181912667 : Int) * (11792217243269307327221596160000 : Int) = (71149504294669956158556241043223 : Int) * 85799672839270405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) - (1 : Rat))) = N3.frac (71149504294669956158556241043223) (11792217243269307327221596160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1619841901577 : Int) * (1179221724326930732722159616 : Int) = (1135384798127419906801015625 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.hi) = N3.frac (1135384798127419906801015625) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11792217243269307327221596160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11792217243269307327221596160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71149504294669956158556241043223 : Int) * 1179221724326930732722159616 + (1135384798127419906801015625 : Int) * 11792217243269307327221596160000) * (11792217243269307327221596160000 : Int) = (82503352275944155226566397293223 : Int) * 11792217243269307327221596160000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.hi)) = N3.frac (82503352275944155226566397293223) (11792217243269307327221596160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7692649589325 : Int) * 188675475892308917235545538560000 ≤ (1320053636062520526166838435975133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60308933057728994700490816094208 rfl
  have hInt80 : (1320053636062520526166838435975133 : Int) * 1099511627776 < ((7692649589325 : Int)+1) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128366542834579922535054722465791 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.lo))) = N3.frac (7692649589325) 1099511627776 := root129_rdn_cert (7692649589325 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11792217243269307327221596160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7692649591381 : Int)-1) * 11792217243269307327221596160000 < (82503352275944155226566397293223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285374388385916280164002562047 rfl
  have hInt84 : (82503352275944155226566397293223 : Int) * 1099511627776 ≤ (7692649591381 : Int) * 11792217243269307327221596160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11506842854883391047057593597952 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.hi))) = N3.frac (7692649591381) 1099511627776 := root129_rup_cert (7692649591381 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082F04.g.lo = N3.frac (7692649589325) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7692649589325 : Int) * 1099511627776 = (7692649589325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.lo))) = q11EdgeS004G009082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082F04.g.hi = N3.frac (7692649591381) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7692649591381 : Int) * 1099511627776 = (7692649591381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F04AtanValue.hi))) = q11EdgeS004G009082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082F04.l.lo = N3.frac (4185933857609) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4185933857609 : Int) * 2199023255552 = (4185933857609 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.lo) = q11EdgeS004G009082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082F04.l.hi = N3.frac (261620866139) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (261620866139 : Int) * 137438953472 = (261620866139 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F04LogValue.hi) = q11EdgeS004G009082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082F04.a.lo = N3.frac (1619841901575) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619841901575 : Int) * 1099511627776 = (1619841901575 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082F04AtanValue.lo = q11EdgeS004G009082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082F04.a.hi = N3.frac (1619841901577) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619841901577 : Int) * 1099511627776 = (1619841901577 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082F04AtanValue.hi = q11EdgeS004G009082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082F04_exact : edge (q11EdgeS004G009082X + frequencyEdge 4) q11EdgeS004G009082Y = q11EdgeS004G009082F04 := by
  rw [q11EdgeS004G009082F04U_exact]
  exact q11EdgeS004G009082F04AtU_exact

end Li2Lean.P0.Q11Data
end
