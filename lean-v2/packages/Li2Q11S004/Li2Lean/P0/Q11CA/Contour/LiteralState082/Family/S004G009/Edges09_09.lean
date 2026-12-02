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
def q11EdgeS004G009082F00U : Rat := ((229747100559176787669 : Rat) / 85799672839270405000)
def q11EdgeS004G009082F00LogArgument : Rat := ((55928007702568641869692262167821910453561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082F00AtanArgument : Rat := ((229747100559176787669 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082F00U_exact : q11EdgeS004G009082X + frequencyEdge 0 = q11EdgeS004G009082F00U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 2 + (1 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (229747100559176787669 : Int) * 85799672839270405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G009082X + frequencyEdge 0) = N3.frac (229747100559176787669) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082F00U = N3.frac (229747100559176787669) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (229747100559176787669 : Int) * 85799672839270405000 = (229747100559176787669 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X + frequencyEdge 0) = q11EdgeS004G009082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082F00LogArgument_exact : q11EdgeS004G009082F00U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082F00LogArgument := by
  have hBridge1 : q11EdgeS004G009082F00U = N3.frac (229747100559176787669) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229747100559176787669 : Int) * (229747100559176787669 : Int) * (7361583859325835640989132708864025000000 : Int) = (52783730215348491021215699667821910453561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082F00U * q11EdgeS004G009082F00U) = N3.frac (52783730215348491021215699667821910453561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00U ^ 2) = (q11EdgeS004G009082F00U * q11EdgeS004G009082F00U) := pow_two q11EdgeS004G009082F00U
  have hBridge8 : (q11EdgeS004G009082F00U ^ 2) = N3.frac (52783730215348491021215699667821910453561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52783730215348491021215699667821910453561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (55928007702568641869692262167821910453561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082F00U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (55928007702568641869692262167821910453561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082F00LogArgument = N3.frac (55928007702568641869692262167821910453561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55928007702568641869692262167821910453561 : Int) * 7361583859325835640989132708864025000000 = (55928007702568641869692262167821910453561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082F00U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082F00AtanArgument_exact : q11EdgeS004G009082F00U / q11EdgeS004G009082Y = q11EdgeS004G009082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G009082F00U = N3.frac (229747100559176787669) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229747100559176787669 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (229747100559176787669 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082F00U / q11EdgeS004G009082Y) = N3.frac (229747100559176787669) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082F00AtanArgument = N3.frac (229747100559176787669) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229747100559176787669 : Int) * 56073857431250000000 = (229747100559176787669 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082F00U / q11EdgeS004G009082Y) = q11EdgeS004G009082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082F00LogK : Int := 3
def q11EdgeS004G009082F00LogDown : Rat := ((522081049085 : Rat) / 549755813888)
def q11EdgeS004G009082F00LogUp : Rat := ((1044162098171 : Rat) / 1099511627776)
def q11EdgeS004G009082F00LogY : Rat := ((-27674764803 : Rat) / 1071836862973)
theorem q11EdgeS004G009082F00LogK_exact : logRed q11EdgeS004G009082F00LogArgument = q11EdgeS004G009082F00LogK := by
  have hBridge1 : q11EdgeS004G009082F00LogArgument = N3.frac (55928007702568641869692262167821910453561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (513169477729999026147855441765358564041 : Int) * 55928007702568641869692262167821910453561 + (-3898691783134135445288903701858395300719 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082F00LogArgument.num = (55928007702568641869692262167821910453561 : Int) ∧ q11EdgeS004G009082F00LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (513169477729999026147855441765358564041) (-3898691783134135445288903701858395300719) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 55928007702568641869692262167821910453561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55928007702568641869692262167821910453561 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55928007702568641869692262167821910453561 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58892670874606685127913061670912200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55928007702568641869692262167821910453561 : Int) * 1 * (58892670874606685127913061670912200000000 : Int) = (55928007702568641869692262167821910453561 : Int) * 7361583859325835640989132708864025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082F00LogArgument / pow2z (3 : Int)) = N3.frac (55928007702568641869692262167821910453561) (58892670874606685127913061670912200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (58892670874606685127913061670912200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58892670874606685127913061670912199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55928007702568641869692262167821910453561 : Int) * 3 ≤ (4 : Int) * 58892670874606685127913061670912200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67786660390720814902575460180183068639317 rfl
  have hBridge42 : (q11EdgeS004G009082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (58892670874606685127913061670912200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58892670874606685127913061670912199999999 rfl
  have hInt45 : (2 : Int) * 58892670874606685127913061670912200000000 ≤ (55928007702568641869692262167821910453561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49998681358492555353250663161641331360683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G009082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55928007702568641869692262167821910453561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G009082F00LogDown_exact : rdn (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK) = q11EdgeS004G009082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogArgument = N3.frac (55928007702568641869692262167821910453561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58892670874606685127913061670912200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55928007702568641869692262167821910453561 : Int) * 1 * (58892670874606685127913061670912200000000 : Int) = (55928007702568641869692262167821910453561 : Int) * 7361583859325835640989132708864025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK) = N3.frac (55928007702568641869692262167821910453561) (58892670874606685127913061670912200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58892670874606685127913061670912200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044162098170 : Int) * 58892670874606685127913061670912200000000 ≤ (55928007702568641869692262167821910453561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55348161848689948685322441422291565710336 rfl
  have hInt18 : (55928007702568641869692262167821910453561 : Int) * 1099511627776 < ((1044162098170 : Int)+1) * 58892670874606685127913061670912200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3544509025916736442590620248620634289663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK)) = N3.frac (1044162098170) 1099511627776 := root129_rdn_cert (1044162098170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F00LogDown = N3.frac (522081049085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044162098170 : Int) * 549755813888 = (522081049085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK)) = q11EdgeS004G009082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F00LogUp_exact : rup (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK) = q11EdgeS004G009082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogArgument = N3.frac (55928007702568641869692262167821910453561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58892670874606685127913061670912200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55928007702568641869692262167821910453561 : Int) * 1 * (58892670874606685127913061670912200000000 : Int) = (55928007702568641869692262167821910453561 : Int) * 7361583859325835640989132708864025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK) = N3.frac (55928007702568641869692262167821910453561) (58892670874606685127913061670912200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (58892670874606685127913061670912200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044162098171 : Int)-1) * 58892670874606685127913061670912200000000 < (55928007702568641869692262167821910453561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55348161848689948685322441422291565710335 rfl
  have hInt18 : (55928007702568641869692262167821910453561 : Int) * 1099511627776 ≤ (1044162098171 : Int) * 58892670874606685127913061670912200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3544509025916736442590620248620634289664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK)) = N3.frac (1044162098171) 1099511627776 := root129_rup_cert (1044162098171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F00LogUp = N3.frac (1044162098171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044162098171 : Int) * 1099511627776 = (1044162098171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082F00LogArgument / pow2z q11EdgeS004G009082F00LogK)) = q11EdgeS004G009082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F00LogY_exact : logCoordinate q11EdgeS004G009082F00LogDown = q11EdgeS004G009082F00LogY := by
  have hBridge1 : q11EdgeS004G009082F00LogDown = N3.frac (522081049085) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522081049085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27674764803 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082F00LogDown - (1 : Rat)) = N3.frac (-27674764803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522081049085 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1071836862973 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082F00LogDown + (1 : Rat)) = N3.frac (1071836862973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27674764803 : Int) * 549755813888 * (1071836862973 : Int) = (-27674764803 : Int) * 549755813888 * (1071836862973 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082F00LogDown - (1 : Rat)) / (q11EdgeS004G009082F00LogDown + (1 : Rat))) = N3.frac (-27674764803) (1071836862973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082F00LogDown = ((q11EdgeS004G009082F00LogDown - (1 : Rat)) / (q11EdgeS004G009082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082F00LogDown = N3.frac (-27674764803) (1071836862973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt23 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27674764803 : Int) * 1071836862973 = (-27674764803 : Int) * 1071836862973 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082F00LogDown = q11EdgeS004G009082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082F00LogH0 : Rat := ((110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844 : Rat) / 110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695)
def q11EdgeS004G009082F00LogH1 : Rat := ((95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783 : Rat) / 287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365)
def q11EdgeS004G009082F00LogH2 : Rat := ((16686747221553939507538656934675856672546912910214622886916592094961756064 : Rat) / 83394003914105212403398880098059484250931288949136797497936755479348596895)
def q11EdgeS004G009082F00LogH3 : Rat := ((14525553747104556411226095878717892406882349006951 : Rat) / 101626152231585614569731185507309044770973578788957)
def q11EdgeS004G009082F00LogH4 : Rat := ((12644069902567929671045300 : Rat) / 113734591821952356261474171)
def q11EdgeS004G009082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F00LogP1 : Rat := ((765892606901367628809 : Rat) / 1148834260827801578398729)
def q11EdgeS004G009082F00LogP2 : Rat := ((586591485306172841197594974772759206758481 : Rat) / 1319820158851761228178327084510507074947708815441)
def q11EdgeS004G009082F00LogP3 : Rat := ((449266081867290001421224555402203496919241965493701786120679129 : Rat) / 1516254616620094770970888729055626986380568889984305409053395554169974489)
def q11EdgeS004G009082F00LogP4 : Rat := ((344089570633701988263274638047988431905800617808318404561604146578984787227465427361 : Rat) / 1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481)
def q11EdgeS004G009082F00LogP5 : Rat := ((263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049 : Rat) / 2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649)
def q11EdgeS004G009082F00LogP6 : Rat := ((201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641 : Rat) / 2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121)
theorem q11EdgeS004G009082F00LogH6_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 6 0 = q11EdgeS004G009082F00LogH6 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082F00LogH5_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 5 1 = q11EdgeS004G009082F00LogH5 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765892606901367628809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1148834260827801578398729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH6)) = q11EdgeS004G009082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 5 0 q11EdgeS004G009082F00LogH6 q11EdgeS004G009082F00LogH5 q11EdgeS004G009082F00LogH6_exact hBridge32
theorem q11EdgeS004G009082F00LogH4_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 4 2 = q11EdgeS004G009082F00LogH4 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH4 = N3.frac (12644069902567929671045300) (113734591821952356261474171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12637176869105817362386019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765892606901367628809 : Int) * (1 : Int) * (12637176869105817362386019 : Int) = (765892606901367628809 : Int) * 1148834260827801578398729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH5) = N3.frac (765892606901367628809) (12637176869105817362386019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12637176869105817362386019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113734591821952356261474171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12637176869105817362386019 + (765892606901367628809 : Int) * 9) * (113734591821952356261474171 : Int) = (12644069902567929671045300 : Int) * 9 * 12637176869105817362386019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH5)) = N3.frac (12644069902567929671045300) (113734591821952356261474171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113734591821952356261474171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113734591821952356261474171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12644069902567929671045300 : Int) * 113734591821952356261474171 = (12644069902567929671045300 : Int) * 113734591821952356261474171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH5)) = q11EdgeS004G009082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 4 1 q11EdgeS004G009082F00LogH5 q11EdgeS004G009082F00LogH4 q11EdgeS004G009082F00LogH5_exact hBridge32
theorem q11EdgeS004G009082F00LogH3_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 3 3 = q11EdgeS004G009082F00LogH3 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH3 = N3.frac (14525553747104556411226095878717892406882349006951) (101626152231585614569731185507309044770973578788957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F00LogH4 = N3.frac (12644069902567929671045300) (113734591821952356261474171) := rfl
  have hInt19 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113734591821952356261474171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14518021747369373509961597929615577824424796969851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765892606901367628809 : Int) * (12644069902567929671045300 : Int) * (14518021747369373509961597929615577824424796969851 : Int) = (1075999962168985894928278443187797493936005300 : Int) * 1148834260827801578398729 * 113734591821952356261474171 := rfl
  have hBridge23 : ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH4) = N3.frac (1075999962168985894928278443187797493936005300) (14518021747369373509961597929615577824424796969851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14518021747369373509961597929615577824424796969851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101626152231585614569731185507309044770973578788957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14518021747369373509961597929615577824424796969851 + (1075999962168985894928278443187797493936005300 : Int) * 7) * (101626152231585614569731185507309044770973578788957 : Int) = (14525553747104556411226095878717892406882349006951 : Int) * 7 * 14518021747369373509961597929615577824424796969851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH4)) = N3.frac (14525553747104556411226095878717892406882349006951) (101626152231585614569731185507309044770973578788957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101626152231585614569731185507309044770973578788957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101626152231585614569731185507309044770973578788957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14525553747104556411226095878717892406882349006951 : Int) * 101626152231585614569731185507309044770973578788957 = (14525553747104556411226095878717892406882349006951 : Int) * 101626152231585614569731185507309044770973578788957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH4)) = q11EdgeS004G009082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 3 2 q11EdgeS004G009082F00LogH4 q11EdgeS004G009082F00LogH3 q11EdgeS004G009082F00LogH4_exact hBridge32
theorem q11EdgeS004G009082F00LogH2_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 2 4 = q11EdgeS004G009082F00LogH2 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH2 = N3.frac (16686747221553939507538656934675856672546912910214622886916592094961756064) (83394003914105212403398880098059484250931288949136797497936755479348596895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F00LogH3 = N3.frac (14525553747104556411226095878717892406882349006951) (101626152231585614569731185507309044770973578788957) := rfl
  have hInt19 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101626152231585614569731185507309044770973578788957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16678800782821042480679776019611896850186257789827359499587351095869719379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765892606901367628809 : Int) * (14525553747104556411226095878717892406882349006951 : Int) * (16678800782821042480679776019611896850186257789827359499587351095869719379 : Int) = (1589287746579405371776183012791964472131024077452677465848199818407337 : Int) * 1148834260827801578398729 * 101626152231585614569731185507309044770973578788957 := rfl
  have hBridge23 : ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH3) = N3.frac (1589287746579405371776183012791964472131024077452677465848199818407337) (16678800782821042480679776019611896850186257789827359499587351095869719379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16678800782821042480679776019611896850186257789827359499587351095869719379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83394003914105212403398880098059484250931288949136797497936755479348596895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16678800782821042480679776019611896850186257789827359499587351095869719379 + (1589287746579405371776183012791964472131024077452677465848199818407337 : Int) * 5) * (83394003914105212403398880098059484250931288949136797497936755479348596895 : Int) = (16686747221553939507538656934675856672546912910214622886916592094961756064 : Int) * 5 * 16678800782821042480679776019611896850186257789827359499587351095869719379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH3)) = N3.frac (16686747221553939507538656934675856672546912910214622886916592094961756064) (83394003914105212403398880098059484250931288949136797497936755479348596895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83394003914105212403398880098059484250931288949136797497936755479348596895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83394003914105212403398880098059484250931288949136797497936755479348596895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16686747221553939507538656934675856672546912910214622886916592094961756064 : Int) * 83394003914105212403398880098059484250931288949136797497936755479348596895 = (16686747221553939507538656934675856672546912910214622886916592094961756064 : Int) * 83394003914105212403398880098059484250931288949136797497936755479348596895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH3)) = q11EdgeS004G009082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 2 3 q11EdgeS004G009082F00LogH3 q11EdgeS004G009082F00LogH2 q11EdgeS004G009082F00LogH3_exact hBridge32
theorem q11EdgeS004G009082F00LogH1_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 1 5 = q11EdgeS004G009082F00LogH1 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH1 = N3.frac (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783) (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F00LogH2 = N3.frac (16686747221553939507538656934675856672546912910214622886916592094961756064) (83394003914105212403398880098059484250931288949136797497936755479348596895) := rfl
  have hInt19 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83394003914105212403398880098059484250931288949136797497936755479348596895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95805888844131853322687652974508917770401569514133979449871008625977254655465362197292087001346455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765892606901367628809 : Int) * (16686747221553939507538656934675856672546912910214622886916592094961756064 : Int) * (95805888844131853322687652974508917770401569514133979449871008625977254655465362197292087001346455 : Int) = (12780256330220099874622382035641608013332745124013673198860976171107409588188014602946356847776 : Int) * 1148834260827801578398729 * 83394003914105212403398880098059484250931288949136797497936755479348596895 := rfl
  have hBridge23 : ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH2) = N3.frac (12780256330220099874622382035641608013332745124013673198860976171107409588188014602946356847776) (95805888844131853322687652974508917770401569514133979449871008625977254655465362197292087001346455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95805888844131853322687652974508917770401569514133979449871008625977254655465362197292087001346455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95805888844131853322687652974508917770401569514133979449871008625977254655465362197292087001346455 + (12780256330220099874622382035641608013332745124013673198860976171107409588188014602946356847776 : Int) * 3) * (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 : Int) = (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783 : Int) * 3 * 95805888844131853322687652974508917770401569514133979449871008625977254655465362197292087001346455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH2)) = N3.frac (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783) (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783 : Int) * 287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 = (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783 : Int) * 287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH2)) = q11EdgeS004G009082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 1 4 q11EdgeS004G009082F00LogH2 q11EdgeS004G009082F00LogH1 q11EdgeS004G009082F00LogH2_exact hBridge32
theorem q11EdgeS004G009082F00LogH0_exact : hsum (q11EdgeS004G009082F00LogY ^ 2) 0 6 = q11EdgeS004G009082F00LogH0 := by
  have hBridge1 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt2 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge6 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge8 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F00LogH0 = N3.frac (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844) (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F00LogH1 = N3.frac (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783) (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365) := rfl
  have hInt19 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (765892606901367628809 : Int) * (95844229613122513622311520120615842594441567749506020469467591554490576884229926241100926071889783 : Int) * (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) = (24468795624949219912289416474385546099395483051515366598642215093282066304816501371352469500037039139239266124101186149 : Int) * 1148834260827801578398729 * 287417666532395559968062958923526753311204708542401938349613025877931763966396086591876261004039365 := rfl
  have hBridge23 : ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH1) = N3.frac (24468795624949219912289416474385546099395483051515366598642215093282066304816501371352469500037039139239266124101186149) (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 + (24468795624949219912289416474385546099395483051515366598642215093282066304816501371352469500037039139239266124101186149 : Int) * 1) * (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) = (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844 : Int) * 1 * 110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH1)) = N3.frac (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844) (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844 : Int) * 110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 = (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844 : Int) * 110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F00LogY ^ 2) * q11EdgeS004G009082F00LogH1)) = q11EdgeS004G009082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 0 5 q11EdgeS004G009082F00LogH1 q11EdgeS004G009082F00LogH0 q11EdgeS004G009082F00LogH1_exact hBridge32
theorem q11EdgeS004G009082F00LogP0_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F00LogP0 := by
  have hBridge1 : q11EdgeS004G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082F00LogP1_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F00LogP1 := by
  have hBridge1 : q11EdgeS004G009082F00LogP1 = N3.frac (765892606901367628809) (1148834260827801578398729) := rfl
  have hBridge2 : q11EdgeS004G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt4 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge8 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge10 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (765892606901367628809 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1 * 1148834260827801578398729 := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogP0 * (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (765892606901367628809 : Int) * 1148834260827801578398729 = (765892606901367628809 : Int) * 1148834260827801578398729 := rfl
  have hBridge19 : (q11EdgeS004G009082F00LogP0 * (q11EdgeS004G009082F00LogY ^ 2)) = q11EdgeS004G009082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 0 q11EdgeS004G009082F00LogP0 q11EdgeS004G009082F00LogP1 q11EdgeS004G009082F00LogP0_exact hBridge19
theorem q11EdgeS004G009082F00LogP2_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F00LogP2 := by
  have hBridge1 : q11EdgeS004G009082F00LogP2 = N3.frac (586591485306172841197594974772759206758481) (1319820158851761228178327084510507074947708815441) := rfl
  have hBridge2 : q11EdgeS004G009082F00LogP1 = N3.frac (765892606901367628809) (1148834260827801578398729) := rfl
  have hBridge3 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt4 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge8 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge10 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge9.trans hBridge8
  have hInt11 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319820158851761228178327084510507074947708815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (765892606901367628809 : Int) * (765892606901367628809 : Int) * (1319820158851761228178327084510507074947708815441 : Int) = (586591485306172841197594974772759206758481 : Int) * 1148834260827801578398729 * 1148834260827801578398729 := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogP1 * (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (586591485306172841197594974772759206758481) (1319820158851761228178327084510507074947708815441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319820158851761228178327084510507074947708815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319820158851761228178327084510507074947708815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586591485306172841197594974772759206758481 : Int) * 1319820158851761228178327084510507074947708815441 = (586591485306172841197594974772759206758481 : Int) * 1319820158851761228178327084510507074947708815441 := rfl
  have hBridge19 : (q11EdgeS004G009082F00LogP1 * (q11EdgeS004G009082F00LogY ^ 2)) = q11EdgeS004G009082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 1 q11EdgeS004G009082F00LogP1 q11EdgeS004G009082F00LogP2 q11EdgeS004G009082F00LogP1_exact hBridge19
theorem q11EdgeS004G009082F00LogP3_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F00LogP3 := by
  have hBridge1 : q11EdgeS004G009082F00LogP3 = N3.frac (449266081867290001421224555402203496919241965493701786120679129) (1516254616620094770970888729055626986380568889984305409053395554169974489) := rfl
  have hBridge2 : q11EdgeS004G009082F00LogP2 = N3.frac (586591485306172841197594974772759206758481) (1319820158851761228178327084510507074947708815441) := rfl
  have hBridge3 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt4 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge8 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge10 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge9.trans hBridge8
  have hInt11 : (1319820158851761228178327084510507074947708815441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1516254616620094770970888729055626986380568889984305409053395554169974489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (586591485306172841197594974772759206758481 : Int) * (765892606901367628809 : Int) * (1516254616620094770970888729055626986380568889984305409053395554169974489 : Int) = (449266081867290001421224555402203496919241965493701786120679129 : Int) * 1319820158851761228178327084510507074947708815441 * 1148834260827801578398729 := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogP2 * (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (449266081867290001421224555402203496919241965493701786120679129) (1516254616620094770970888729055626986380568889984305409053395554169974489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1516254616620094770970888729055626986380568889984305409053395554169974489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1516254616620094770970888729055626986380568889984305409053395554169974489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (449266081867290001421224555402203496919241965493701786120679129 : Int) * 1516254616620094770970888729055626986380568889984305409053395554169974489 = (449266081867290001421224555402203496919241965493701786120679129 : Int) * 1516254616620094770970888729055626986380568889984305409053395554169974489 := rfl
  have hBridge19 : (q11EdgeS004G009082F00LogP2 * (q11EdgeS004G009082F00LogY ^ 2)) = q11EdgeS004G009082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 2 q11EdgeS004G009082F00LogP2 q11EdgeS004G009082F00LogP3 q11EdgeS004G009082F00LogP2_exact hBridge19
theorem q11EdgeS004G009082F00LogP4_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F00LogP4 := by
  have hBridge1 : q11EdgeS004G009082F00LogP4 = N3.frac (344089570633701988263274638047988431905800617808318404561604146578984787227465427361) (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481) := rfl
  have hBridge2 : q11EdgeS004G009082F00LogP3 = N3.frac (449266081867290001421224555402203496919241965493701786120679129) (1516254616620094770970888729055626986380568889984305409053395554169974489) := rfl
  have hBridge3 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt4 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge8 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge10 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge9.trans hBridge8
  have hInt11 : (1516254616620094770970888729055626986380568889984305409053395554169974489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (449266081867290001421224555402203496919241965493701786120679129 : Int) * (765892606901367628809 : Int) * (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 : Int) = (344089570633701988263274638047988431905800617808318404561604146578984787227465427361 : Int) * 1516254616620094770970888729055626986380568889984305409053395554169974489 * 1148834260827801578398729 := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogP3 * (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (344089570633701988263274638047988431905800617808318404561604146578984787227465427361) (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344089570633701988263274638047988431905800617808318404561604146578984787227465427361 : Int) * 1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 = (344089570633701988263274638047988431905800617808318404561604146578984787227465427361 : Int) * 1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 := rfl
  have hBridge19 : (q11EdgeS004G009082F00LogP3 * (q11EdgeS004G009082F00LogY ^ 2)) = q11EdgeS004G009082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 3 q11EdgeS004G009082F00LogP3 q11EdgeS004G009082F00LogP4 q11EdgeS004G009082F00LogP3_exact hBridge19
theorem q11EdgeS004G009082F00LogP5_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F00LogP5 := by
  have hBridge1 : q11EdgeS004G009082F00LogP5 = N3.frac (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049) (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649) := rfl
  have hBridge2 : q11EdgeS004G009082F00LogP4 = N3.frac (344089570633701988263274638047988431905800617808318404561604146578984787227465427361) (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481) := rfl
  have hBridge3 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt4 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge8 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge10 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge9.trans hBridge8
  have hInt11 : (1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344089570633701988263274638047988431905800617808318404561604146578984787227465427361 : Int) * (765892606901367628809 : Int) * (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 : Int) = (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049 : Int) * 1741925251711488242230684599536525777643664900256981444543109247745040993735733858132583400024481 * 1148834260827801578398729 := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogP4 * (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049) (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049 : Int) * 2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 = (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049 : Int) * 2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 := rfl
  have hBridge19 : (q11EdgeS004G009082F00LogP4 * (q11EdgeS004G009082F00LogY ^ 2)) = q11EdgeS004G009082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 4 q11EdgeS004G009082F00LogP4 q11EdgeS004G009082F00LogP5 q11EdgeS004G009082F00LogP4_exact hBridge19
theorem q11EdgeS004G009082F00LogP6_exact : (q11EdgeS004G009082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F00LogP6 := by
  have hBridge1 : q11EdgeS004G009082F00LogP6 = N3.frac (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641) (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121) := rfl
  have hBridge2 : q11EdgeS004G009082F00LogP5 = N3.frac (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049) (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649) := rfl
  have hBridge3 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hInt4 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge8 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge10 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge9.trans hBridge8
  have hInt11 : (2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (263535658260218287598347707290697221685050246908816655074060506159151742291200597830123894345410400443049 : Int) * (765892606901367628809 : Int) * (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 : Int) = (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641 : Int) * 2001183408967249801081162572538617881583217056434405400605436658056402117419023725997952485396844708795277456939379284649 * 1148834260827801578398729 := rfl
  have hBridge15 : (q11EdgeS004G009082F00LogP5 * (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641) (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641 : Int) * 2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 = (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641 : Int) * 2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 := rfl
  have hBridge19 : (q11EdgeS004G009082F00LogP5 * (q11EdgeS004G009082F00LogY ^ 2)) = q11EdgeS004G009082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00LogY ^ 2) 5 q11EdgeS004G009082F00LogP5 q11EdgeS004G009082F00LogP6 q11EdgeS004G009082F00LogP5_exact hBridge19
def q11EdgeS004G009082F00LogPositive : QI := ⟨((2229578880571 : Rat) / 1099511627776), ((2229578880573 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082F00LogPositive_exact : logPos q11EdgeS004G009082F00LogArgument q11EdgeS004G009082F00LogK = q11EdgeS004G009082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082F00LogArgument q11EdgeS004G009082F00LogK q11EdgeS004G009082F00LogDown q11EdgeS004G009082F00LogUp q11EdgeS004G009082F00LogY q11EdgeS004G009082F00LogH0 q11EdgeS004G009082F00LogP6 q11EdgeS004G009082F00LogPositive
    q11EdgeS004G009082F00LogDown_exact q11EdgeS004G009082F00LogUp_exact q11EdgeS004G009082F00LogY_exact q11EdgeS004G009082F00LogH0_exact q11EdgeS004G009082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F00LogDown = N3.frac (522081049085) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G009082F00LogUp = N3.frac (1044162098171) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082F00LogY = N3.frac (-27674764803) (1071836862973) := rfl
  have hBridge7 : q11EdgeS004G009082F00LogH0 = N3.frac (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844) (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695) := rfl
  have hBridge8 : q11EdgeS004G009082F00LogP6 = N3.frac (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641) (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522081049085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522081049084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1071836862973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071836862972 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27674764803 : Int) * 1 < (0 : Int) * 1071836862973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27674764802 rfl
  have hBridge16 : q11EdgeS004G009082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082F00LogY) = N3.frac (27674764803) (1071836862973) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27674764803) (1071836862973))
  have hInt18 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27674764803 : Int) * (110089556288823688279376230906098369033176333586943812399897658408195398524351121431258739166326496022879499397789961841844 : Int) * (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) = (-3046702577559825110666724945874891941375053536044539359743322677717243021828270553799378338666410074940305052644217331967377383816732 : Int) * 1071836862973 * 110065087493198739059463941489623983487076938103892297033299016193102116458046304929887386696826458983740260131665860655695 := rfl
  have hBridge22 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0) = N3.frac (-3046702577559825110666724945874891941375053536044539359743322677717243021828270553799378338666410074940305052644217331967377383816732) (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3046702577559825110666724945874891941375053536044539359743322677717243021828270553799378338666410074940305052644217331967377383816732 : Int) * (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) = (-6093405155119650221333449891749783882750107072089078719486645355434486043656541107598756677332820149880610105288434663934754767633464 : Int) * 1 * 117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) = N3.frac (-6093405155119650221333449891749783882750107072089078719486645355434486043656541107598756677332820149880610105288434663934754767633464) (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2464183026313023560592817844417789307641435696523773387175006559820187703429084850415150603552007891291410569332058228732700487724703758461527779967561522733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27674764803 : Int) * (201840012316386521810187919018258378980240201220554988791095374484144535372916982664712062394977040971645769055012240176198641 : Int) * (2464183026313023560592817844417789307641435696523773387175006559820187703429084850415150603552007891291410569332058228732700487724703758461527779967561522733 : Int) = (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * 1071836862973 * 2299028062421750574068663199091374424968721015147553153883260772843036416723658471211480792552959500787705671449113317034540682040935138910811121 := rfl
  have hBridge32 : ((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) = N3.frac (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723) (2464183026313023560592817844417789307641435696523773387175006559820187703429084850415150603552007891291410569332058228732700487724703758461527779967561522733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1071836862973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27674764803 : Int) * (-27674764803 : Int) * (1148834260827801578398729 : Int) = (765892606901367628809 : Int) * 1071836862973 * 1071836862973 := rfl
  have hBridge37 : (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) = N3.frac (765892606901367628809) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082F00LogY ^ 2) = (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogY) := pow_two q11EdgeS004G009082F00LogY
  have hBridge39 : (q11EdgeS004G009082F00LogY ^ 2) = N3.frac (765892606901367628809) (1148834260827801578398729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1148834260827801578398729 - (765892606901367628809 : Int) * 1) * (1148834260827801578398729 : Int) = (1148068368220900210769920 : Int) * 1 * 1148834260827801578398729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2)) = N3.frac (1148068368220900210769920) (1148834260827801578398729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2464183026313023560592817844417789307641435696523773387175006559820187703429084850415150603552007891291410569332058228732700487724703758461527779967561522733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1148834260827801578398729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2462540230980174525930130737929051154457601406443473459351814808836446301058663732375229870561494362212148318426075305286627597834270604137947894271275171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1148068368220900210769920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * 1148834260827801578398729 * (2462540230980174525930130737929051154457601406443473459351814808836446301058663732375229870561494362212148318426075305286627597834270604137947894271275171840 : Int) = (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * 2464183026313023560592817844417789307641435696523773387175006559820187703429084850415150603552007891291410569332058228732700487724703758461527779967561522733 * (1148068368220900210769920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))) = N3.frac (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723) (2462540230980174525930130737929051154457601406443473459351814808836446301058663732375229870561494362212148318426075305286627597834270604137947894271275171840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2462540230980174525930130737929051154457601406443473459351814808836446301058663732375229870561494362212148318426075305286627597834270604137947894271275171840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * (1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 : Int) = (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * 1 * 2462540230980174525930130737929051154457601406443473459351814808836446301058663732375229870561494362212148318426075305286627597834270604137947894271275171840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2)))) = N3.frac (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723) (1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G009082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G009082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1044162098171 : Int) * 549755813888 - (522081049085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G009082F00LogUp - q11EdgeS004G009082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044162098170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522081049085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1044162098170 : Int) = (1 : Int) * 1099511627776 * (522081049085 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082F00LogUp - q11EdgeS004G009082F00LogDown) / q11EdgeS004G009082F00LogDown) = N3.frac (1) (1044162098170) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6093405155119650221333449891749783882750107072089078719486645355434486043656541107598756677332820149880610105288434663934754767633464 : Int) * 1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 - (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * 117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235) * (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 : Int) = (-699564571334703815802402664263574592967565289737552883596432831664707267480910773912262539225018655067704118923053004560289006220233573226000070483495220241 : Int) * 117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 * 1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) = N3.frac (-699564571334703815802402664263574592967565289737552883596432831664707267480910773912262539225018655067704118923053004560289006220233573226000070483495220241) (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-699564571334703815802402664263574592967565289737552883596432831664707267480910773912262539225018655067704118923053004560289006220233573226000070483495220241 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120) * (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 : Int) = (2619202797664115884454606688124688825682500607526928363985192322064839526246149158347219616130382529302486867602411640199006637146252896524664929911895669959169303799927487 : Int) * 13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogK : Rat) * L2.lo)) = N3.frac (2619202797664115884454606688124688825682500607526928363985192322064839526246149158347219616130382529302486867602411640199006637146252896524664929911895669959169303799927487) (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2708794254078191978523143811721956269903361547087820805286996289720090931164530105612752857617643798433363150268682835815290357617697664551742683698402689024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6093405155119650221333449891749783882750107072089078719486645355434486043656541107598756677332820149880610105288434663934754767633464 : Int) * 1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 + (5585874868690620213936180468062311300962186553224252843921865789589907469103191391290334534498050497475191250427519315162444668283232723 : Int) * 117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235) * (2708794254078191978523143811721956269903361547087820805286996289720090931164530105612752857617643798433363150268682835815290357617697664551742683698402689024 : Int) = (-139912914266940763135902683430476189652193863888036406995052945498754740982925945308256914980949688891863351832819178723166959742165629658485257556252820067 : Int) * 117971818101558912946735035553248591090132498822770010413230332037501701305839265440424681267287444411716014033767716025840273647081235 * 1231270115490087262965065368964525577228800703221736729675907404418223150529331866187614935280747181106074159213037652643313798917135302068973947135637585920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) = N3.frac (-139912914266940763135902683430476189652193863888036406995052945498754740982925945308256914980949688891863351832819178723166959742165629658485257556252820067) (2708794254078191978523143811721956269903361547087820805286996289720090931164530105612752857617643798433363150268682835815290357617697664551742683698402689024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2708794254078191978523143811721956269903361547087820805286996289720090931164530105612752857617643798433363150268682835815290357617697664551742683698402689024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044162098170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-139912914266940763135902683430476189652193863888036406995052945498754740982925945308256914980949688891863351832819178723166959742165629658485257556252820067 : Int) * 1044162098170 + (1 : Int) * 2708794254078191978523143811721956269903361547087820805286996289720090931164530105612752857617643798433363150268682835815290357617697664551742683698402689024) * (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 : Int) = (-699564571321732677104259494906658376288397160328753015564050501705500969636132680713369307348926696174024639909574594684263358583043212196838331296648661999 : Int) * 2708794254078191978523143811721956269903361547087820805286996289720090931164530105612752857617643798433363150268682835815290357617697664551742683698402689024 * 1044162098170 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogUp - q11EdgeS004G009082F00LogDown) / q11EdgeS004G009082F00LogDown)) = N3.frac (-699564571321732677104259494906658376288397160328753015564050501705500969636132680713369307348926696174024639909574594684263358583043212196838331296648661999) (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-699564571321732677104259494906658376288397160328753015564050501705500969636132680713369307348926696174024639909574594684263358583043212196838331296648661999 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120) * (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 : Int) = (2619202797665352908641577883647768611635737691589946133997183131807340175691118625276149383342636091321631953116265005796972458878890359480749285700232616752751851965771073 : Int) * 13543971270390959892615719058609781349516807735439104026434981448600454655822650528063764288088218992166815751343414179076451788088488322758713418492013445120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogUp - q11EdgeS004G009082F00LogDown) / q11EdgeS004G009082F00LogDown)) + ((q11EdgeS004G009082F00LogK : Rat) * L2.hi)) = N3.frac (2619202797665352908641577883647768611635737691589946133997183131807340175691118625276149383342636091321631953116265005796972458878890359480749285700232616752751851965771073) (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2229578880571 : Int) * 1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 ≤ (2619202797664115884454606688124688825682500607526928363985192322064839526246149158347219616130382529302486867602411640199006637146252896524664929911895669959169303799927487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 924451960823654192615541762379802192975513136038025788033556866409949427703745156178343592177965077858810092671427474316656805904525245236555712934352677830933462135078912 rfl
  have hInt115 : (2619202797664115884454606688124688825682500607526928363985192322064839526246149158347219616130382529302486867602411640199006637146252896524664929911895669959169303799927487 : Int) * 1099511627776 < ((2229578880571 : Int)+1) * 1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367201793447944613061463915664496107721509086045934175424979419810644468763716480180276506707401265846063540841395075415213062191682213522629450419759322169066537864921087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogK : Rat) * L2.lo))) = N3.frac (2229578880571) 1099511627776 := root129_rdn_cert (2229578880571 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2229578880573 : Int)-1) * 1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 < (2619202797665352908641577883647768611635737691589946133997183131807340175691118625276149383342636091321631953116265005796972458878890359480749285700232616752751851965771073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992920683967037547744755314500870006854906982651680082904229060164885048882851572945391162216980983401567865954045172250440498331528622480054634554092082283537909204123647 rfl
  have hInt119 : (2619202797665352908641577883647768611635737691589946133997183131807340175691118625276149383342636091321631953116265005796972458878890359480749285700232616752751851965771073 : Int) * 1099511627776 ≤ (2229578880573 : Int) * 1291653754271598805677005678044298300697022222083959963458536286220593896467461636358620098885366343704873633512822549731869868096207458759185163354112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298733070304561257932250363543428293842115239432279880554307226055708847584610063413228936668385360303305767558777377481429369764678836279130528800019917716462090795876352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogUp - q11EdgeS004G009082F00LogDown) / q11EdgeS004G009082F00LogDown)) + ((q11EdgeS004G009082F00LogK : Rat) * L2.hi))) = N3.frac (2229578880573) 1099511627776 := root129_rup_cert (2229578880573 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082F00LogPositive.lo = N3.frac (2229578880571) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G009082F00LogPositive.hi = N3.frac (2229578880573) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2229578880571 : Int) * 1099511627776 = (2229578880571 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogK : Rat) * L2.lo))) = q11EdgeS004G009082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2229578880573 : Int) * 1099511627776 = (2229578880573 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082F00LogY * q11EdgeS004G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F00LogY) * q11EdgeS004G009082F00LogP6) / ((1 : Rat) - (q11EdgeS004G009082F00LogY ^ 2))))) + ((q11EdgeS004G009082F00LogUp - q11EdgeS004G009082F00LogDown) / q11EdgeS004G009082F00LogDown)) + ((q11EdgeS004G009082F00LogK : Rat) * L2.hi))) = q11EdgeS004G009082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082F00LogValue : QI := ⟨((2229578880571 : Rat) / 1099511627776), ((2229578880573 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082F00LogValue_exact : logI q11EdgeS004G009082F00LogArgument = q11EdgeS004G009082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082F00LogArgument q11EdgeS004G009082F00LogK q11EdgeS004G009082F00LogPositive q11EdgeS004G009082F00LogValue q11EdgeS004G009082F00LogK_exact q11EdgeS004G009082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F00LogArgument = N3.frac (55928007702568641869692262167821910453561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (55928007702568641869692262167821910453561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55928007702568641869692262167821910453560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F00LogPositive.lo = N3.frac (2229578880571) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082F00LogPositive.hi = N3.frac (2229578880573) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082F00LogValue.lo = N3.frac (2229578880571) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082F00LogValue.hi = N3.frac (2229578880573) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2229578880571 : Int) * 1099511627776 = (2229578880571 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082F00LogPositive.lo = q11EdgeS004G009082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2229578880573 : Int) * 1099511627776 = (2229578880573 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082F00LogPositive.hi = q11EdgeS004G009082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082F00AtanMagnitude : Rat := ((229747100559176787669 : Rat) / 56073857431250000000)
def q11EdgeS004G009082F00AtanReduced : Rat := ((56073857431250000000 : Rat) / 229747100559176787669)
def q11EdgeS004G009082F00AtanRatio : Rat := ((-5451670834176787669 : Rat) / 975062259667957150676)
def q11EdgeS004G009082F00AtanDown : Rat := ((-6147479727 : Rat) / 1099511627776)
def q11EdgeS004G009082F00AtanUp : Rat := ((-3073739863 : Rat) / 549755813888)
def q11EdgeS004G009082F00AtanIndex : Nat := 1
theorem q11EdgeS004G009082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082F00AtanArgument = q11EdgeS004G009082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082F00AtanArgument = N3.frac (229747100559176787669) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (229747100559176787669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229747100559176787669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082F00AtanMagnitude = N3.frac (229747100559176787669) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229747100559176787669 : Int) * 56073857431250000000 = (229747100559176787669 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082F00AtanArgument = q11EdgeS004G009082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082F00AtanMagnitude = q11EdgeS004G009082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G009082F00AtanMagnitude = N3.frac (229747100559176787669) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (229747100559176787669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173673243127926787668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (229747100559176787669 : Int) = (56073857431250000000 : Int) * 1 * (229747100559176787669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082F00AtanMagnitude) = N3.frac (56073857431250000000) (229747100559176787669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082F00AtanReduced = N3.frac (56073857431250000000) (229747100559176787669) := rfl
  have hInt14 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 229747100559176787669 = (56073857431250000000 : Int) * 229747100559176787669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082F00AtanMagnitude) = q11EdgeS004G009082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082F00AtanIndex_exact : atIdx q11EdgeS004G009082F00AtanReduced = q11EdgeS004G009082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G009082F00AtanReduced = N3.frac (56073857431250000000) (229747100559176787669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (229747100559176787669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229747100559176787668 rfl
  have hInt12 : (1 : Int) * 229747100559176787669 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218843758890823212331 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (229747100559176787669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229747100559176787668 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (56073857431250000000 : Int) * 8 < (3 : Int) * 229747100559176787669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240650442227530363006 rfl
  have hBridge25 : q11EdgeS004G009082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082F00AtanIndex]
theorem q11EdgeS004G009082F00AtanRatio_exact : (q11EdgeS004G009082F00AtanReduced - (q11EdgeS004G009082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082F00AtanReduced * ((q11EdgeS004G009082F00AtanIndex : Rat) / 4)) = q11EdgeS004G009082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G009082F00AtanReduced = N3.frac (56073857431250000000) (229747100559176787669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918988402236707150676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 4 - (1 : Int) * 229747100559176787669) * (918988402236707150676 : Int) = (-5451670834176787669 : Int) * 229747100559176787669 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082F00AtanReduced - ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5451670834176787669) (918988402236707150676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (229747100559176787669 : Int) = (14018464357812500000 : Int) * 229747100559176787669 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082F00AtanReduced * ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (14018464357812500000) (229747100559176787669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 229747100559176787669 + (14018464357812500000 : Int) * 1) * (229747100559176787669 : Int) = (243765564916989287669 : Int) * 1 * 229747100559176787669 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082F00AtanReduced * ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (243765564916989287669) (229747100559176787669) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (918988402236707150676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (229747100559176787669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (975062259667957150676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243765564916989287669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5451670834176787669 : Int) * 229747100559176787669 * (975062259667957150676 : Int) = (-5451670834176787669 : Int) * 918988402236707150676 * (243765564916989287669 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F00AtanReduced - ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F00AtanReduced * ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5451670834176787669) (975062259667957150676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082F00AtanRatio = N3.frac (-5451670834176787669) (975062259667957150676) := rfl
  have hInt35 : (975062259667957150676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (975062259667957150676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5451670834176787669 : Int) * 975062259667957150676 = (-5451670834176787669 : Int) * 975062259667957150676 := rfl
  have hBridge38 : ((q11EdgeS004G009082F00AtanReduced - ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F00AtanReduced * ((q11EdgeS004G009082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082F00AtanDown_exact : rdn q11EdgeS004G009082F00AtanRatio = q11EdgeS004G009082F00AtanDown := by
  have hBridge1 : q11EdgeS004G009082F00AtanRatio = N3.frac (-5451670834176787669) (975062259667957150676) := rfl
  have hInt2 : 0 < (975062259667957150676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6147479727 : Int) * 975062259667957150676 ≤ (-5451670834176787669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 886912752388479651308 rfl
  have hInt4 : (-5451670834176787669 : Int) * 1099511627776 < ((-6147479727 : Int)+1) * 975062259667957150676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88149507279477499367 rfl
  have hBridge5 : (rdn q11EdgeS004G009082F00AtanRatio) = N3.frac (-6147479727) 1099511627776 := root129_rdn_cert (-6147479727 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6147479727 : Int) * 1099511627776 = (-6147479727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082F00AtanRatio) = q11EdgeS004G009082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082F00AtanUp_exact : rup q11EdgeS004G009082F00AtanRatio = q11EdgeS004G009082F00AtanUp := by
  have hBridge1 : q11EdgeS004G009082F00AtanRatio = N3.frac (-5451670834176787669) (975062259667957150676) := rfl
  have hInt2 : 0 < (975062259667957150676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6147479726 : Int)-1) * 975062259667957150676 < (-5451670834176787669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886912752388479651307 rfl
  have hInt4 : (-5451670834176787669 : Int) * 1099511627776 ≤ (-6147479726 : Int) * 975062259667957150676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88149507279477499368 rfl
  have hBridge5 : (rup q11EdgeS004G009082F00AtanRatio) = N3.frac (-6147479726) 1099511627776 := root129_rup_cert (-6147479726 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F00AtanUp = N3.frac (-3073739863) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6147479726 : Int) * 549755813888 = (-3073739863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082F00AtanRatio) = q11EdgeS004G009082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082F00AtanH0 : Rat := ((994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G009082F00AtanH1 : Rat := ((822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G009082F00AtanH2 : Rat := ((136044186282579011148692850403718458286779588117746098688048100511853796157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G009082F00AtanH3 : Rat := ((16076127141870688956138700412116909433990611789511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G009082F00AtanH4 : Rat := ((13297843892197976037817175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F00AtanP1 : Rat := ((37791506993875994529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082F00AtanP2 : Rat := ((1428198000868178208786833849008837931841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082F00AtanP3 : Rat := ((53973754738449470483627106812240890998936562965053390897889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082F00AtanP4 : Rat := ((2039749529683860763619610461185763899830483525602353810711385481057226161649281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082F00AtanP5 : Rat := ((77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082F00AtanP6 : Rat := ((2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082F00AtanH6_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 6 0 = q11EdgeS004G009082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082F00AtanH5_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 5 1 = q11EdgeS004G009082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37791506993875994529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH6)) = q11EdgeS004G009082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F00AtanDown ^ 2) 5 0 q11EdgeS004G009082F00AtanH6 q11EdgeS004G009082F00AtanH5 q11EdgeS004G009082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1cb172e7d04a1495 : q11EdgeS004G009082F00AtanH4 = N3.frac (13297843892197976037817175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanH4_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 4 2 = q11EdgeS004G009082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH4 = N3.frac (13297843892197976037817175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cb172e7d04a1495
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37791506993875994529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-37791506993875994529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH5) = N3.frac (-37791506993875994529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-37791506993875994529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297843892197976037817175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH5)) = N3.frac (13297843892197976037817175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297843892197976037817175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297843892197976037817175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH5)) = q11EdgeS004G009082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F00AtanDown ^ 2) 4 1 q11EdgeS004G009082F00AtanH5 q11EdgeS004G009082F00AtanH4 q11EdgeS004G009082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ac53891e5aacd4d : q11EdgeS004G009082F00AtanH3 = N3.frac (16076127141870688956138700412116909433990611789511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanH3_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 3 3 = q11EdgeS004G009082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH3 = N3.frac (16076127141870688956138700412116909433990611789511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ac53891e5aacd4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F00AtanH4 = N3.frac (13297843892197976037817175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cb172e7d04a1495
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37791506993875994529 : Int) * (13297843892197976037817175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-55838395606163443118963966029111746378026175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH4) = N3.frac (-55838395606163443118963966029111746378026175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-55838395606163443118963966029111746378026175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076127141870688956138700412116909433990611789511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH4)) = N3.frac (16076127141870688956138700412116909433990611789511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076127141870688956138700412116909433990611789511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076127141870688956138700412116909433990611789511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH4)) = q11EdgeS004G009082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F00AtanDown ^ 2) 3 2 q11EdgeS004G009082F00AtanH4 q11EdgeS004G009082F00AtanH3 q11EdgeS004G009082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7e9ab7e675d17e2 : q11EdgeS004G009082F00AtanH2 = N3.frac (136044186282579011148692850403718458286779588117746098688048100511853796157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanH2_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 2 4 = q11EdgeS004G009082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH2 = N3.frac (136044186282579011148692850403718458286779588117746098688048100511853796157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7e9ab7e675d17e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F00AtanH3 = N3.frac (16076127141870688956138700412116909433990611789511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ac53891e5aacd4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-37791506993875994529 : Int) * (16076127141870688956138700412116909433990611789511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-607541071316445844211430697253486387334388335312217463115397535585319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH3) = N3.frac (-607541071316445844211430697253486387334388335312217463115397535585319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-607541071316445844211430697253486387334388335312217463115397535585319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136044186282579011148692850403718458286779588117746098688048100511853796157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH3)) = N3.frac (136044186282579011148692850403718458286779588117746098688048100511853796157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136044186282579011148692850403718458286779588117746098688048100511853796157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136044186282579011148692850403718458286779588117746098688048100511853796157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH3)) = q11EdgeS004G009082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F00AtanDown ^ 2) 2 3 q11EdgeS004G009082F00AtanH3 q11EdgeS004G009082F00AtanH2 q11EdgeS004G009082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b041dba150999084 : q11EdgeS004G009082F00AtanH1 = N3.frac (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanH1_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 1 5 = q11EdgeS004G009082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH1 = N3.frac (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b041dba150999084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F00AtanH2 = N3.frac (136044186282579011148692850403718458286779588117746098688048100511853796157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c7e9ab7e675d17e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-37791506993875994529 : Int) * (136044186282579011148692850403718458286779588117746098688048100511853796157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-5141314817374253336786646880617713932003082414516995028187856906275913830598088050982413225053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH2) = N3.frac (-5141314817374253336786646880617713932003082414516995028187856906275913830598088050982413225053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-5141314817374253336786646880617713932003082414516995028187856906275913830598088050982413225053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH2)) = N3.frac (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH2)) = q11EdgeS004G009082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F00AtanDown ^ 2) 1 4 q11EdgeS004G009082F00AtanH2 q11EdgeS004G009082F00AtanH1 q11EdgeS004G009082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1fb5a9f6a71153a1 : q11EdgeS004G009082F00AtanH0 = N3.frac (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanH0_exact : hsum (-q11EdgeS004G009082F00AtanDown ^ 2) 0 6 = q11EdgeS004G009082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge8 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (-37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F00AtanH0 = N3.frac (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1fb5a9f6a71153a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F00AtanH1 = N3.frac (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b041dba150999084
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-37791506993875994529 : Int) * (822339584885098258962072996934635710980245231860067765444526455440835766684054817494687456230906601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-10359150724508757644132261251303318066410279739373792468479487050154836067455636157249524078053709310881520645395328643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH1) = N3.frac (-10359150724508757644132261251303318066410279739373792468479487050154836067455636157249524078053709310881520645395328643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-10359150724508757644132261251303318066410279739373792468479487050154836067455636157249524078053709310881520645395328643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH1)) = N3.frac (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F00AtanDown ^ 2)) * q11EdgeS004G009082F00AtanH1)) = q11EdgeS004G009082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F00AtanDown ^ 2) 0 5 q11EdgeS004G009082F00AtanH1 q11EdgeS004G009082F00AtanH0 q11EdgeS004G009082F00AtanH1_exact hBridge33
theorem q11EdgeS004G009082F00AtanP0_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_96707201f5db4f6c : q11EdgeS004G009082F00AtanP1 = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanP1_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP1 = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_96707201f5db4f6c
  have hBridge2 : q11EdgeS004G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge10 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37791506993875994529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00AtanP0 * (q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37791506993875994529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (37791506993875994529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F00AtanP0 * (q11EdgeS004G009082F00AtanDown ^ 2)) = q11EdgeS004G009082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00AtanDown ^ 2) 0 q11EdgeS004G009082F00AtanP0 q11EdgeS004G009082F00AtanP1 q11EdgeS004G009082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf42af6538e12fc1 : q11EdgeS004G009082F00AtanP2 = N3.frac (1428198000868178208786833849008837931841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanP2_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP2 = N3.frac (1428198000868178208786833849008837931841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf42af6538e12fc1
  have hBridge2 : q11EdgeS004G009082F00AtanP1 = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_96707201f5db4f6c
  have hBridge3 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge10 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37791506993875994529 : Int) * (37791506993875994529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1428198000868178208786833849008837931841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00AtanP1 * (q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (1428198000868178208786833849008837931841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1428198000868178208786833849008837931841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1428198000868178208786833849008837931841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F00AtanP1 * (q11EdgeS004G009082F00AtanDown ^ 2)) = q11EdgeS004G009082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00AtanDown ^ 2) 1 q11EdgeS004G009082F00AtanP1 q11EdgeS004G009082F00AtanP2 q11EdgeS004G009082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f4f056e6595a02c : q11EdgeS004G009082F00AtanP3 = N3.frac (53973754738449470483627106812240890998936562965053390897889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanP3_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP3 = N3.frac (53973754738449470483627106812240890998936562965053390897889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f4f056e6595a02c
  have hBridge2 : q11EdgeS004G009082F00AtanP2 = N3.frac (1428198000868178208786833849008837931841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf42af6538e12fc1
  have hBridge3 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge10 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1428198000868178208786833849008837931841 : Int) * (37791506993875994529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53973754738449470483627106812240890998936562965053390897889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00AtanP2 * (q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (53973754738449470483627106812240890998936562965053390897889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53973754738449470483627106812240890998936562965053390897889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53973754738449470483627106812240890998936562965053390897889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F00AtanP2 * (q11EdgeS004G009082F00AtanDown ^ 2)) = q11EdgeS004G009082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00AtanDown ^ 2) 2 q11EdgeS004G009082F00AtanP2 q11EdgeS004G009082F00AtanP3 q11EdgeS004G009082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2d85e9b49dc2c2aa : q11EdgeS004G009082F00AtanP4 = N3.frac (2039749529683860763619610461185763899830483525602353810711385481057226161649281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanP4_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP4 = N3.frac (2039749529683860763619610461185763899830483525602353810711385481057226161649281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d85e9b49dc2c2aa
  have hBridge2 : q11EdgeS004G009082F00AtanP3 = N3.frac (53973754738449470483627106812240890998936562965053390897889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f4f056e6595a02c
  have hBridge3 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge10 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53973754738449470483627106812240890998936562965053390897889 : Int) * (37791506993875994529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2039749529683860763619610461185763899830483525602353810711385481057226161649281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00AtanP3 * (q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (2039749529683860763619610461185763899830483525602353810711385481057226161649281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2039749529683860763619610461185763899830483525602353810711385481057226161649281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2039749529683860763619610461185763899830483525602353810711385481057226161649281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F00AtanP3 * (q11EdgeS004G009082F00AtanDown ^ 2)) = q11EdgeS004G009082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00AtanDown ^ 2) 3 q11EdgeS004G009082F00AtanP3 q11EdgeS004G009082F00AtanP4 q11EdgeS004G009082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c10f992bbd3be94e : q11EdgeS004G009082F00AtanP5 = N3.frac (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanP5_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP5 = N3.frac (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c10f992bbd3be94e
  have hBridge2 : q11EdgeS004G009082F00AtanP4 = N3.frac (2039749529683860763619610461185763899830483525602353810711385481057226161649281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d85e9b49dc2c2aa
  have hBridge3 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge10 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2039749529683860763619610461185763899830483525602353810711385481057226161649281 : Int) * (37791506993875994529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00AtanP4 * (q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F00AtanP4 * (q11EdgeS004G009082F00AtanDown ^ 2)) = q11EdgeS004G009082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00AtanDown ^ 2) 4 q11EdgeS004G009082F00AtanP4 q11EdgeS004G009082F00AtanP5 q11EdgeS004G009082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_483ce4614199b149 : q11EdgeS004G009082F00AtanP6 = N3.frac (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanP6_exact : (q11EdgeS004G009082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G009082F00AtanP6 = N3.frac (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_483ce4614199b149
  have hBridge2 : q11EdgeS004G009082F00AtanP5 = N3.frac (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c10f992bbd3be94e
  have hBridge3 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6147479727 : Int) * (-6147479727 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (37791506993875994529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F00AtanDown ^ 2) = (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanDown) := pow_two q11EdgeS004G009082F00AtanDown
  have hBridge10 : (q11EdgeS004G009082F00AtanDown ^ 2) = N3.frac (37791506993875994529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77085208616802894556102213864366292493600565701309856170611816079798306800567514578442472772783649 : Int) * (37791506993875994529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F00AtanP5 * (q11EdgeS004G009082F00AtanDown ^ 2)) = N3.frac (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F00AtanP5 * (q11EdgeS004G009082F00AtanDown ^ 2)) = q11EdgeS004G009082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F00AtanDown ^ 2) 5 q11EdgeS004G009082F00AtanP5 q11EdgeS004G009082F00AtanP6 q11EdgeS004G009082F00AtanP5_exact hBridge19
def q11EdgeS004G009082F00AtanSeries : QI := ⟨((-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287 : Rat) / (5005 * 2 ^ 520)), ((-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G009082F00AtanShifted : QI := ⟨((392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961 : Rat) / (477313995361328125 * 2 ^ 520)), ((392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G009082F00AtanPositive : QI := ⟨((2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G009082F00AtanValue : QI := ⟨((1463899353183 : Rat) / 1099511627776), ((1463899353185 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5326ed58bc292667 : q11EdgeS004G009082F00AtanSeries.lo = N3.frac (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d4c4ae5b518d65e : q11EdgeS004G009082F00AtanSeries.hi = N3.frac (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanSeries_exact : atser q11EdgeS004G009082F00AtanRatio = q11EdgeS004G009082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082F00AtanRatio q11EdgeS004G009082F00AtanDown q11EdgeS004G009082F00AtanUp q11EdgeS004G009082F00AtanH0 q11EdgeS004G009082F00AtanP6 q11EdgeS004G009082F00AtanSeries
    q11EdgeS004G009082F00AtanDown_exact q11EdgeS004G009082F00AtanUp_exact q11EdgeS004G009082F00AtanH0_exact q11EdgeS004G009082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F00AtanDown = N3.frac (-6147479727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082F00AtanUp = N3.frac (-3073739863) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082F00AtanH0 = N3.frac (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1fb5a9f6a71153a1
  have hBridge7 : q11EdgeS004G009082F00AtanP6 = N3.frac (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_483ce4614199b149
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6147479727 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6147479726 rfl
  have hBridge11 : q11EdgeS004G009082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-6147479727 : Int) * (994155843912735298259884748959908268298870319959511678647335372781099179640416404296256211488775011393511839688862389621117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-6111552895932116603169939871587520415146982068953101505304232986741794815615790995249470762125068870605808053821755527888591968595059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanH0) = N3.frac (-6111552895932116603169939871587520415146982068953101505304232986741794815615790995249470762125068870605808053821755527888591968595059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082F00AtanDown) = N3.frac (6147479727) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6147479727) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6147479727 : Int) * (2913166200566296667934721439180489719195362006726215241797153130607360398951864227740598793706708718749747393624656321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) = N3.frac (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) / (13 : Rat)) = N3.frac (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-6111552895932116603169939871587520415146982068953101505304232986741794815615790995249470762125068870605808053821755527888591968595059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanH0) - (((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) / (13 : Rat))) = N3.frac (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-6111552895932116603169939871587520415146982068953101505304232986741794815615790995249470762125068870605808053821755527888591968595059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17908630159362924685596351006754324042685410688775445838386401916723331249539217388891842099152647032408216888678663780689904367 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-96049383219827629091377986168126446603862792539147661517134053865281638315206013211445790431731877795902144948502958392637868185773194855384189328090441815697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanH0) + (((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) / (13 : Rat))) = N3.frac (-96049383219827629091377986168126446603862792539147661517134053865281638315206013211445790431731877795902144948502958392637868185773194855384189328090441815697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3073739863 : Int) * 1099511627776 - (-6147479727 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G009082F00AtanUp - q11EdgeS004G009082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-96049383219827629091377986168126446603862792539147661517134053865281638315206013211445790431731877795902144948502958392637868185773194855384189328090441815697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanH0) + (((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F00AtanUp - q11EdgeS004G009082F00AtanDown)) = N3.frac (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082F00AtanSeries.lo = N3.frac (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5326ed58bc292667
  have hBridge53 : q11EdgeS004G009082F00AtanSeries.hi = N3.frac (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d4c4ae5b518d65e
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanH0) - (((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) / (13 : Rat))) = q11EdgeS004G009082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082F00AtanDown * q11EdgeS004G009082F00AtanH0) + (((-q11EdgeS004G009082F00AtanDown) * q11EdgeS004G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F00AtanUp - q11EdgeS004G009082F00AtanDown)) = q11EdgeS004G009082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_845f998413a47f74 : q11EdgeS004G009082F00AtanShifted.lo = N3.frac (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32ace345b7ec5f5f : q11EdgeS004G009082F00AtanShifted.hi = N3.frac (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanShifted_exact : atanS q11EdgeS004G009082F00AtanReduced = q11EdgeS004G009082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082F00AtanReduced q11EdgeS004G009082F00AtanRatio q11EdgeS004G009082F00AtanIndex q11EdgeS004G009082F00AtanSeries q11EdgeS004G009082F00AtanShifted
    q11EdgeS004G009082F00AtanIndex_exact q11EdgeS004G009082F00AtanRatio_exact q11EdgeS004G009082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082F00AtanSeries.lo = N3.frac (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5326ed58bc292667
  have hBridge9 : q11EdgeS004G009082F00AtanSeries.hi = N3.frac (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d4c4ae5b518d65e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-96049383219827629091377986181916091826572244547056851792334883378149404545563106507003319907608842858047342337949676808985406400727521859666760439221668178287 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082F00AtanSeries.lo) = N3.frac (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-96049383204203277597046445050061552468747995178875927813095873255231557732281027658652863503029745750069367632848024602375228038181477737109351460132459484817 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082F00AtanSeries.hi) = N3.frac (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082F00AtanShifted.lo = N3.frac (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_845f998413a47f74
  have hBridge21 : q11EdgeS004G009082F00AtanShifted.hi = N3.frac (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32ace345b7ec5f5f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082F00AtanSeries.lo) = q11EdgeS004G009082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082F00AtanSeries.hi) = q11EdgeS004G009082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a18a2f95eea17419 : q11EdgeS004G009082F00AtanPositive.lo = N3.frac (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_039db0a3c3f46e1c : q11EdgeS004G009082F00AtanPositive.hi = N3.frac (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F00AtanPositive_exact : atanP q11EdgeS004G009082F00AtanMagnitude = q11EdgeS004G009082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082F00AtanMagnitude q11EdgeS004G009082F00AtanReduced q11EdgeS004G009082F00AtanShifted q11EdgeS004G009082F00AtanPositive
    q11EdgeS004G009082F00AtanReduced_exact q11EdgeS004G009082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F00AtanMagnitude = N3.frac (229747100559176787669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (229747100559176787669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173673243127926787668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082F00AtanShifted.lo = N3.frac (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_845f998413a47f74
  have hBridge24 : q11EdgeS004G009082F00AtanShifted.hi = N3.frac (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32ace345b7ec5f5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (392196399947871168366065472137086023223354675686414793460605771980883892061948518393933811192499629156271241074522249602708166862970245233709857621762520348409696566354049087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F00AtanShifted.hi) = N3.frac (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (392196399946381114089724047822510041989633070112037419094639687138189124073047249581604127885091833665162214575097102331144489418411109241942622387594678389815190015412864961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F00AtanShifted.lo) = N3.frac (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082F00AtanPositive.lo = N3.frac (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a18a2f95eea17419
  have hBridge46 : q11EdgeS004G009082F00AtanPositive.hi = N3.frac (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039db0a3c3f46e1c
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F00AtanShifted.hi) = q11EdgeS004G009082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F00AtanShifted.lo) = q11EdgeS004G009082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082F00AtanValue_exact : atanI q11EdgeS004G009082F00AtanArgument = q11EdgeS004G009082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082F00AtanArgument q11EdgeS004G009082F00AtanMagnitude q11EdgeS004G009082F00AtanPositive q11EdgeS004G009082F00AtanValue
    q11EdgeS004G009082F00AtanMagnitude_exact q11EdgeS004G009082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F00AtanArgument = N3.frac (229747100559176787669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (229747100559176787669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229747100559176787669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F00AtanPositive.lo = N3.frac (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a18a2f95eea17419
  have hBridge10 : q11EdgeS004G009082F00AtanPositive.hi = N3.frac (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039db0a3c3f46e1c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1463899353183 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 738561517869787794258633459574698779886555523758166138141381037509926094028378421135975210844928669069907335449968574940702866478462709978670780799916215830328577462766665728 rfl
  have hInt13 : (2181289486547739601630931042070180471991026748083799268526925597649406902847462776340355738551932298786692850703016983109539523743666654255968339264750251223088627848328841153 : Int) * 1099511627776 < ((1463899353183 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 899770481382231211682967983687514595797873820286387788995006292222188871072161193583101470364186361584111449955875240599410370422752929244520147258566472169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G009082F00AtanPositive.lo) = N3.frac (1463899353183) 1099511627776 := root129_rdn_cert (1463899353183 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1463899353185 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 738561530479343379050253384220854744093364187999051722046476061041015758893089995011737865475532153865540850883770526392730070614050966621563885406186466179257458715938258943 rfl
  have hInt17 : (2181289486549229655915464126381016548254456360874487709771313829212324440472045981801345996684842792351397260608487705534373295115255009325436140683424171377799089039562438719 : Int) * 1099511627776 ≤ (1463899353185 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 899770468772675626891348059041358631591065156045502205089911268691099206207449619707338815733582876788477934522073289147383166287164672601627042652296221820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G009082F00AtanPositive.hi) = N3.frac (1463899353185) 1099511627776 := root129_rup_cert (1463899353185 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082F00AtanValue.lo = N3.frac (1463899353183) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082F00AtanValue.hi = N3.frac (1463899353185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463899353183 : Int) * 1099511627776 = (1463899353183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082F00AtanPositive.lo) = q11EdgeS004G009082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1463899353185 : Int) * 1099511627776 = (1463899353185 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082F00AtanPositive.hi) = q11EdgeS004G009082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082F00 : EV := ⟨⟨((997632204395 : Rat) / 1099511627776), ((62352012775 : Rat) / 68719476736)⟩, ⟨((2229578880571 : Rat) / 2199023255552), ((2229578880573 : Rat) / 2199023255552)⟩, ⟨((1463899353183 : Rat) / 1099511627776), ((1463899353185 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082F00AtU_exact : edge q11EdgeS004G009082F00U q11EdgeS004G009082Y = q11EdgeS004G009082F00 := by
  refine q11Edge082_exact q11EdgeS004G009082F00U q11EdgeS004G009082Y q11EdgeS004G009082F00LogArgument q11EdgeS004G009082F00AtanArgument q11EdgeS004G009082F00LogValue q11EdgeS004G009082F00AtanValue q11EdgeS004G009082F00
    q11EdgeS004G009082F00LogArgument_exact q11EdgeS004G009082F00AtanArgument_exact q11EdgeS004G009082F00LogValue_exact q11EdgeS004G009082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F00U = N3.frac (229747100559176787669) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (229747100559176787669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229747100559176787669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082F00LogValue.lo = N3.frac (2229578880571) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082F00LogValue.hi = N3.frac (2229578880573) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2229578880571 : Int) * (2199023255552 : Int) = (2229578880571 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) = N3.frac (2229578880571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2229578880573 : Int) * (2199023255552 : Int) = (2229578880573 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) = N3.frac (2229578880573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082F00AtanValue.lo = N3.frac (1463899353183) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082F00AtanValue.hi = N3.frac (1463899353185) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2229578880571 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (30555625019 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) - (1 : Rat)) = N3.frac (30555625019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229747100559176787669 : Int) * (30555625019 : Int) * (188675475892308917235545538560000 : Int) = (7020066253888691143342947090711 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) - (1 : Rat))) = N3.frac (7020066253888691143342947090711) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1463899353183 : Int) * (1179221724326930732722159616 : Int) = (1026081045301032911139609375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.lo) = N3.frac (1026081045301032911139609375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7020066253888691143342947090711 : Int) * 1179221724326930732722159616 + (1026081045301032911139609375 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (171193033502053956925680447090711 : Int) * 188675475892308917235545538560000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.lo)) = N3.frac (171193033502053956925680447090711) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2229578880573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (30555625021 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) - (1 : Rat)) = N3.frac (30555625021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (229747100559176787669 : Int) * (30555625021 : Int) * (188675475892308917235545538560000 : Int) = (7020066254348185344461300666049 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) - (1 : Rat))) = N3.frac (7020066254348185344461300666049) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1463899353185 : Int) * (1179221724326930732722159616 : Int) = (1026081045302434757575390625 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.hi) = N3.frac (1026081045302434757575390625) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7020066254348185344461300666049 : Int) * 1179221724326930732722159616 + (1026081045302434757575390625 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (171193033502737746556523800666049 : Int) * 188675475892308917235545538560000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.hi)) = N3.frac (171193033502737746556523800666049) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (997632204395 : Int) * 188675475892308917235545538560000 ≤ (171193033502053956925680447090711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34823290723791953102821167988736 rfl
  have hInt80 : (171193033502053956925680447090711 : Int) * 1099511627776 < ((997632204395 : Int)+1) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153852185168516964132724370571263 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.lo))) = N3.frac (997632204395) 1099511627776 := root129_rdn_cert (997632204395 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((997632204400 : Int)-1) * 188675475892308917235545538560000 < (171193033502737746556523800666049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31956037219482109451232843137023 rfl
  have hInt84 : (171193033502737746556523800666049 : Int) * 1099511627776 ≤ (997632204400 : Int) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156719438672826807784312695422976 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.hi))) = N3.frac (997632204400) 1099511627776 := root129_rup_cert (997632204400 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082F00.g.lo = N3.frac (997632204395) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (997632204395 : Int) * 1099511627776 = (997632204395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.lo))) = q11EdgeS004G009082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082F00.g.hi = N3.frac (62352012775) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (997632204400 : Int) * 68719476736 = (62352012775 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F00AtanValue.hi))) = q11EdgeS004G009082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082F00.l.lo = N3.frac (2229578880571) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2229578880571 : Int) * 2199023255552 = (2229578880571 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.lo) = q11EdgeS004G009082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082F00.l.hi = N3.frac (2229578880573) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2229578880573 : Int) * 2199023255552 = (2229578880573 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F00LogValue.hi) = q11EdgeS004G009082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082F00.a.lo = N3.frac (1463899353183) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1463899353183 : Int) * 1099511627776 = (1463899353183 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082F00AtanValue.lo = q11EdgeS004G009082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082F00.a.hi = N3.frac (1463899353185) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1463899353185 : Int) * 1099511627776 = (1463899353185 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082F00AtanValue.hi = q11EdgeS004G009082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082F00_exact : edge (q11EdgeS004G009082X + frequencyEdge 0) q11EdgeS004G009082Y = q11EdgeS004G009082F00 := by
  rw [q11EdgeS004G009082F00U_exact]
  exact q11EdgeS004G009082F00AtU_exact

end Li2Lean.P0.Q11Data
end
