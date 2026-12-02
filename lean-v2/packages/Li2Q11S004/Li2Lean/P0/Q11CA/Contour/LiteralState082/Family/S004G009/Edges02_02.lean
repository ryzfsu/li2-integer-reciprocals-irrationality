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
def q11EdgeS004G009082P02U : Rat := ((143947427719906382669 : Rat) / 85799672839270405000)
def q11EdgeS004G009082P02LogArgument : Rat := ((23865139434397823298901647633564663563561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082P02AtanArgument : Rat := ((143947427719906382669 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082P02U_exact : q11EdgeS004G009082X - pinnedEdge 2 = q11EdgeS004G009082P02U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (16 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (143947427719906382669 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 2) = N3.frac (143947427719906382669) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P02U = N3.frac (143947427719906382669) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143947427719906382669 : Int) * 85799672839270405000 = (143947427719906382669 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 2) = q11EdgeS004G009082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P02LogArgument_exact : q11EdgeS004G009082P02U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P02LogArgument := by
  have hBridge1 : q11EdgeS004G009082P02U = N3.frac (143947427719906382669) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143947427719906382669 : Int) * (143947427719906382669 : Int) * (7361583859325835640989132708864025000000 : Int) = (20720861947177672450425085133564663563561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082P02U * q11EdgeS004G009082P02U) = N3.frac (20720861947177672450425085133564663563561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02U ^ 2) = (q11EdgeS004G009082P02U * q11EdgeS004G009082P02U) := pow_two q11EdgeS004G009082P02U
  have hBridge8 : (q11EdgeS004G009082P02U ^ 2) = N3.frac (20720861947177672450425085133564663563561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((20720861947177672450425085133564663563561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (23865139434397823298901647633564663563561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P02U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (23865139434397823298901647633564663563561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P02LogArgument = N3.frac (23865139434397823298901647633564663563561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23865139434397823298901647633564663563561 : Int) * 7361583859325835640989132708864025000000 = (23865139434397823298901647633564663563561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P02U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P02AtanArgument_exact : q11EdgeS004G009082P02U / q11EdgeS004G009082Y = q11EdgeS004G009082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P02U = N3.frac (143947427719906382669) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143947427719906382669 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (143947427719906382669 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P02U / q11EdgeS004G009082Y) = N3.frac (143947427719906382669) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P02AtanArgument = N3.frac (143947427719906382669) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (143947427719906382669 : Int) * 56073857431250000000 = (143947427719906382669 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P02U / q11EdgeS004G009082Y) = q11EdgeS004G009082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P02LogK : Int := 2
def q11EdgeS004G009082P02LogDown : Rat := ((891112524425 : Rat) / 1099511627776)
def q11EdgeS004G009082P02LogUp : Rat := ((445556262213 : Rat) / 549755813888)
def q11EdgeS004G009082P02LogY : Rat := ((-208399103351 : Rat) / 1990624152201)
theorem q11EdgeS004G009082P02LogK_exact : logRed q11EdgeS004G009082P02LogArgument = q11EdgeS004G009082P02LogK := by
  have hBridge1 : q11EdgeS004G009082P02LogArgument = N3.frac (23865139434397823298901647633564663563561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (639029573430848786444472493763275654041 : Int) * 23865139434397823298901647633564663563561 + (-2071637050403388702638967482082030522242 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P02LogArgument.num = (23865139434397823298901647633564663563561 : Int) ∧ q11EdgeS004G009082P02LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (639029573430848786444472493763275654041) (-2071637050403388702638967482082030522242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23865139434397823298901647633564663563561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23865139434397823298901647633564663563561 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23865139434397823298901647633564663563561 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23865139434397823298901647633564663563561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (23865139434397823298901647633564663563561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P02LogArgument / pow2z (2 : Int)) = N3.frac (23865139434397823298901647633564663563561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29446335437303342563956530835456100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29446335437303342563956530835456099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23865139434397823298901647633564663563561 : Int) * 3 ≤ (4 : Int) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46189923446019900359121180441130409309317 rfl
  have hBridge42 : (q11EdgeS004G009082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29446335437303342563956530835456100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29446335437303342563956530835456099999999 rfl
  have hInt45 : (2 : Int) * 29446335437303342563956530835456100000000 ≤ (23865139434397823298901647633564663563561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12702747428586784768791881229781790690683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23865139434397823298901647633564663563561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G009082P02LogDown_exact : rdn (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK) = q11EdgeS004G009082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogArgument = N3.frac (23865139434397823298901647633564663563561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23865139434397823298901647633564663563561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (23865139434397823298901647633564663563561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK) = N3.frac (23865139434397823298901647633564663563561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29446335437303342563956530835456100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (891112524425 : Int) * 29446335437303342563956530835456100000000 ≤ (23865139434397823298901647633564663563561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15240755068712573760422040859509449070336 rfl
  have hInt18 : (23865139434397823298901647633564663563561 : Int) * 1099511627776 < ((891112524425 : Int)+1) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14205580368590768803534489975946650929663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK)) = N3.frac (891112524425) 1099511627776 := root129_rdn_cert (891112524425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P02LogDown = N3.frac (891112524425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (891112524425 : Int) * 1099511627776 = (891112524425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK)) = q11EdgeS004G009082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P02LogUp_exact : rup (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK) = q11EdgeS004G009082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogArgument = N3.frac (23865139434397823298901647633564663563561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23865139434397823298901647633564663563561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (23865139434397823298901647633564663563561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK) = N3.frac (23865139434397823298901647633564663563561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29446335437303342563956530835456100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((891112524426 : Int)-1) * 29446335437303342563956530835456100000000 < (23865139434397823298901647633564663563561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15240755068712573760422040859509449070335 rfl
  have hInt18 : (23865139434397823298901647633564663563561 : Int) * 1099511627776 ≤ (891112524426 : Int) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14205580368590768803534489975946650929664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK)) = N3.frac (891112524426) 1099511627776 := root129_rup_cert (891112524426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P02LogUp = N3.frac (445556262213) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (891112524426 : Int) * 549755813888 = (445556262213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P02LogArgument / pow2z q11EdgeS004G009082P02LogK)) = q11EdgeS004G009082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P02LogY_exact : logCoordinate q11EdgeS004G009082P02LogDown = q11EdgeS004G009082P02LogY := by
  have hBridge1 : q11EdgeS004G009082P02LogDown = N3.frac (891112524425) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((891112524425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-208399103351 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P02LogDown - (1 : Rat)) = N3.frac (-208399103351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((891112524425 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1990624152201 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P02LogDown + (1 : Rat)) = N3.frac (1990624152201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-208399103351 : Int) * 1099511627776 * (1990624152201 : Int) = (-208399103351 : Int) * 1099511627776 * (1990624152201 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P02LogDown - (1 : Rat)) / (q11EdgeS004G009082P02LogDown + (1 : Rat))) = N3.frac (-208399103351) (1990624152201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P02LogDown = ((q11EdgeS004G009082P02LogDown - (1 : Rat)) / (q11EdgeS004G009082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P02LogDown = N3.frac (-208399103351) (1990624152201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt23 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-208399103351 : Int) * 1990624152201 = (-208399103351 : Int) * 1990624152201 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P02LogDown = q11EdgeS004G009082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P02LogH0 : Rat := ((125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604 : Rat) / 125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795)
def q11EdgeS004G009082P02LogH1 : Rat := ((10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009 : Rat) / 31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795)
def q11EdgeS004G009082P02LogH2 : Rat := ((1609610459899436214027321252585947605552486057216921596601377615040325478944 : Rat) / 7985003100296965686455249505995786743120388935885308030413082402862780860795)
def q11EdgeS004G009082P02LogH3 : Rat := ((58069471585829536192746983596903004840404092916957 : Rat) / 403019951721592183814896140443693206406665459652559)
def q11EdgeS004G009082P02LogH4 : Rat := ((1628863012780850265164860 : Rat) / 14529476556195150048196137)
def q11EdgeS004G009082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P02LogP1 : Rat := ((43430186277500779429201 : Rat) / 3962584515325950013144401)
def q11EdgeS004G009082P02LogP2 : Rat := ((1886181080098417008517029106586064879371498401 : Rat) / 15702076041100994174606343134169865184675277648801)
def q11EdgeS004G009082P02LogP3 : Rat := ((81917195661771868857381080556092513034996182800110054965880864207601 : Rat) / 62220803378937394959391554592174961634704329370534867769452590152177513201)
def q11EdgeS004G009082P02LogP4 : Rat := ((3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801 : Rat) / 246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601)
def q11EdgeS004G009082P02LogP5 : Rat := ((154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001 : Rat) / 976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001)
def q11EdgeS004G009082P02LogP6 : Rat := ((6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201 : Rat) / 3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401)
theorem q11EdgeS004G009082P02LogH6_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 6 0 = q11EdgeS004G009082P02LogH6 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P02LogH5_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 5 1 = q11EdgeS004G009082P02LogH5 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43430186277500779429201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3962584515325950013144401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH6)) = q11EdgeS004G009082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 5 0 q11EdgeS004G009082P02LogH6 q11EdgeS004G009082P02LogH5 q11EdgeS004G009082P02LogH6_exact hBridge32
theorem q11EdgeS004G009082P02LogH4_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 4 2 = q11EdgeS004G009082P02LogH4 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH4 = N3.frac (1628863012780850265164860) (14529476556195150048196137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43588429668585450144588411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43430186277500779429201 : Int) * (1 : Int) * (43588429668585450144588411 : Int) = (43430186277500779429201 : Int) * 3962584515325950013144401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH5) = N3.frac (43430186277500779429201) (43588429668585450144588411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43588429668585450144588411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14529476556195150048196137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43588429668585450144588411 + (43430186277500779429201 : Int) * 9) * (14529476556195150048196137 : Int) = (1628863012780850265164860 : Int) * 9 * 43588429668585450144588411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH5)) = N3.frac (1628863012780850265164860) (14529476556195150048196137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14529476556195150048196137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14529476556195150048196137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1628863012780850265164860 : Int) * 14529476556195150048196137 = (1628863012780850265164860 : Int) * 14529476556195150048196137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH5)) = q11EdgeS004G009082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 4 1 q11EdgeS004G009082P02LogH5 q11EdgeS004G009082P02LogH4 q11EdgeS004G009082P02LogH5_exact hBridge32
theorem q11EdgeS004G009082P02LogH3_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 3 3 = q11EdgeS004G009082P02LogH3 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH3 = N3.frac (58069471585829536192746983596903004840404092916957) (403019951721592183814896140443693206406665459652559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P02LogH4 = N3.frac (1628863012780850265164860) (14529476556195150048196137) := rfl
  have hInt19 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14529476556195150048196137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57574278817370311973556591491956172343809351378937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43430186277500779429201 : Int) * (1628863012780850265164860 : Int) * (57574278817370311973556591491956172343809351378937 : Int) = (70741824065603459884341729278118928084963076860 : Int) * 3962584515325950013144401 * 14529476556195150048196137 := rfl
  have hBridge23 : ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH4) = N3.frac (70741824065603459884341729278118928084963076860) (57574278817370311973556591491956172343809351378937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57574278817370311973556591491956172343809351378937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (403019951721592183814896140443693206406665459652559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57574278817370311973556591491956172343809351378937 + (70741824065603459884341729278118928084963076860 : Int) * 7) * (403019951721592183814896140443693206406665459652559 : Int) = (58069471585829536192746983596903004840404092916957 : Int) * 7 * 57574278817370311973556591491956172343809351378937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH4)) = N3.frac (58069471585829536192746983596903004840404092916957) (403019951721592183814896140443693206406665459652559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403019951721592183814896140443693206406665459652559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (403019951721592183814896140443693206406665459652559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58069471585829536192746983596903004840404092916957 : Int) * 403019951721592183814896140443693206406665459652559 = (58069471585829536192746983596903004840404092916957 : Int) * 403019951721592183814896140443693206406665459652559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH4)) = q11EdgeS004G009082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 3 2 q11EdgeS004G009082P02LogH4 q11EdgeS004G009082P02LogH3 q11EdgeS004G009082P02LogH4_exact hBridge32
theorem q11EdgeS004G009082P02LogH2_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 2 4 = q11EdgeS004G009082P02LogH2 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH2 = N3.frac (1609610459899436214027321252585947605552486057216921596601377615040325478944) (7985003100296965686455249505995786743120388935885308030413082402862780860795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P02LogH3 = N3.frac (58069471585829536192746983596903004840404092916957) (403019951721592183814896140443693206406665459652559) := rfl
  have hInt19 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (403019951721592183814896140443693206406665459652559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1597000620059393137291049901199157348624077787177061606082616480572556172159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43430186277500779429201 : Int) * (58069471585829536192746983596903004840404092916957 : Int) * (1597000620059393137291049901199157348624077787177061606082616480572556172159 : Int) = (2521967968008615347254270277358051385681654007971998103752226893553861357 : Int) * 3962584515325950013144401 * 403019951721592183814896140443693206406665459652559 := rfl
  have hBridge23 : ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH3) = N3.frac (2521967968008615347254270277358051385681654007971998103752226893553861357) (1597000620059393137291049901199157348624077787177061606082616480572556172159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1597000620059393137291049901199157348624077787177061606082616480572556172159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7985003100296965686455249505995786743120388935885308030413082402862780860795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1597000620059393137291049901199157348624077787177061606082616480572556172159 + (2521967968008615347254270277358051385681654007971998103752226893553861357 : Int) * 5) * (7985003100296965686455249505995786743120388935885308030413082402862780860795 : Int) = (1609610459899436214027321252585947605552486057216921596601377615040325478944 : Int) * 5 * 1597000620059393137291049901199157348624077787177061606082616480572556172159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH3)) = N3.frac (1609610459899436214027321252585947605552486057216921596601377615040325478944) (7985003100296965686455249505995786743120388935885308030413082402862780860795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7985003100296965686455249505995786743120388935885308030413082402862780860795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7985003100296965686455249505995786743120388935885308030413082402862780860795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1609610459899436214027321252585947605552486057216921596601377615040325478944 : Int) * 7985003100296965686455249505995786743120388935885308030413082402862780860795 = (1609610459899436214027321252585947605552486057216921596601377615040325478944 : Int) * 7985003100296965686455249505995786743120388935885308030413082402862780860795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH3)) = q11EdgeS004G009082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 2 3 q11EdgeS004G009082P02LogH3 q11EdgeS004G009082P02LogH2 q11EdgeS004G009082P02LogH3_exact hBridge32
theorem q11EdgeS004G009082P02LogH1_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 1 5 = q11EdgeS004G009082P02LogH1 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH1 = N3.frac (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009) (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P02LogH2 = N3.frac (1609610459899436214027321252585947605552486057216921596601377615040325478944) (7985003100296965686455249505995786743120388935885308030413082402862780860795) := rfl
  have hInt19 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7985003100296965686455249505995786743120388935885308030413082402862780860795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43430186277500779429201 : Int) * (1609610459899436214027321252585947605552486057216921596601377615040325478944 : Int) * (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) = (69905682107646213269830601134250982867995636152478451802881680959803739880837314157430833264243744 : Int) * 3962584515325950013144401 * 7985003100296965686455249505995786743120388935885308030413082402862780860795 := rfl
  have hBridge23 : ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH2) = N3.frac (69905682107646213269830601134250982867995636152478451802881680959803739880837314157430833264243744) (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 + (69905682107646213269830601134250982867995636152478451802881680959803739880837314157430833264243744 : Int) * 3) * (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) = (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009 : Int) * 3 * 31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH2)) = N3.frac (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009) (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009 : Int) * 31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 = (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009 : Int) * 31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH2)) = q11EdgeS004G009082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 1 4 q11EdgeS004G009082P02LogH2 q11EdgeS004G009082P02LogH1 q11EdgeS004G009082P02LogH2_exact hBridge32
theorem q11EdgeS004G009082P02LogH0_exact : hsum (q11EdgeS004G009082P02LogY ^ 2) 0 6 = q11EdgeS004G009082P02LogH0 := by
  have hBridge1 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt2 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge6 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge8 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P02LogH0 = N3.frac (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604) (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P02LogH1 = N3.frac (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009) (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795) := rfl
  have hInt19 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43430186277500779429201 : Int) * (10616988895463132878647762479456560598207505879118166936146291342545127099316674567581787453069130009 : Int) * (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) = (461097805436121110744578943493558255005088613534719656429514444872960055995116652597645255646508792668831948994500679992809 : Int) * 3962584515325950013144401 * 31641249640066459996133795634966928846018530728897065453030228984755970078307511760273069859414658795 := rfl
  have hBridge23 : ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH1) = N3.frac (461097805436121110744578943493558255005088613534719656429514444872960055995116652597645255646508792668831948994500679992809) (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 + (461097805436121110744578943493558255005088613534719656429514444872960055995116652597645255646508792668831948994500679992809 : Int) * 1) * (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) = (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604 : Int) * 1 * 125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH1)) = N3.frac (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604) (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604 : Int) * 125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 = (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604 : Int) * 125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P02LogY ^ 2) * q11EdgeS004G009082P02LogH1)) = q11EdgeS004G009082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 0 5 q11EdgeS004G009082P02LogH1 q11EdgeS004G009082P02LogH0 q11EdgeS004G009082P02LogH1_exact hBridge32
theorem q11EdgeS004G009082P02LogP0_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P02LogP0 := by
  have hBridge1 : q11EdgeS004G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P02LogP1_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P02LogP1 := by
  have hBridge1 : q11EdgeS004G009082P02LogP1 = N3.frac (43430186277500779429201) (3962584515325950013144401) := rfl
  have hBridge2 : q11EdgeS004G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt4 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge8 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge10 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43430186277500779429201 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1 * 3962584515325950013144401 := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogP0 * (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43430186277500779429201 : Int) * 3962584515325950013144401 = (43430186277500779429201 : Int) * 3962584515325950013144401 := rfl
  have hBridge19 : (q11EdgeS004G009082P02LogP0 * (q11EdgeS004G009082P02LogY ^ 2)) = q11EdgeS004G009082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 0 q11EdgeS004G009082P02LogP0 q11EdgeS004G009082P02LogP1 q11EdgeS004G009082P02LogP0_exact hBridge19
theorem q11EdgeS004G009082P02LogP2_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P02LogP2 := by
  have hBridge1 : q11EdgeS004G009082P02LogP2 = N3.frac (1886181080098417008517029106586064879371498401) (15702076041100994174606343134169865184675277648801) := rfl
  have hBridge2 : q11EdgeS004G009082P02LogP1 = N3.frac (43430186277500779429201) (3962584515325950013144401) := rfl
  have hBridge3 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt4 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge8 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge10 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge9.trans hBridge8
  have hInt11 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15702076041100994174606343134169865184675277648801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43430186277500779429201 : Int) * (43430186277500779429201 : Int) * (15702076041100994174606343134169865184675277648801 : Int) = (1886181080098417008517029106586064879371498401 : Int) * 3962584515325950013144401 * 3962584515325950013144401 := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogP1 * (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (1886181080098417008517029106586064879371498401) (15702076041100994174606343134169865184675277648801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15702076041100994174606343134169865184675277648801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15702076041100994174606343134169865184675277648801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1886181080098417008517029106586064879371498401 : Int) * 15702076041100994174606343134169865184675277648801 = (1886181080098417008517029106586064879371498401 : Int) * 15702076041100994174606343134169865184675277648801 := rfl
  have hBridge19 : (q11EdgeS004G009082P02LogP1 * (q11EdgeS004G009082P02LogY ^ 2)) = q11EdgeS004G009082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 1 q11EdgeS004G009082P02LogP1 q11EdgeS004G009082P02LogP2 q11EdgeS004G009082P02LogP1_exact hBridge19
theorem q11EdgeS004G009082P02LogP3_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P02LogP3 := by
  have hBridge1 : q11EdgeS004G009082P02LogP3 = N3.frac (81917195661771868857381080556092513034996182800110054965880864207601) (62220803378937394959391554592174961634704329370534867769452590152177513201) := rfl
  have hBridge2 : q11EdgeS004G009082P02LogP2 = N3.frac (1886181080098417008517029106586064879371498401) (15702076041100994174606343134169865184675277648801) := rfl
  have hBridge3 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt4 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge8 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge10 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge9.trans hBridge8
  have hInt11 : (15702076041100994174606343134169865184675277648801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62220803378937394959391554592174961634704329370534867769452590152177513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1886181080098417008517029106586064879371498401 : Int) * (43430186277500779429201 : Int) * (62220803378937394959391554592174961634704329370534867769452590152177513201 : Int) = (81917195661771868857381080556092513034996182800110054965880864207601 : Int) * 15702076041100994174606343134169865184675277648801 * 3962584515325950013144401 := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogP2 * (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (81917195661771868857381080556092513034996182800110054965880864207601) (62220803378937394959391554592174961634704329370534867769452590152177513201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62220803378937394959391554592174961634704329370534867769452590152177513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62220803378937394959391554592174961634704329370534867769452590152177513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81917195661771868857381080556092513034996182800110054965880864207601 : Int) * 62220803378937394959391554592174961634704329370534867769452590152177513201 = (81917195661771868857381080556092513034996182800110054965880864207601 : Int) * 62220803378937394959391554592174961634704329370534867769452590152177513201 := rfl
  have hBridge19 : (q11EdgeS004G009082P02LogP2 * (q11EdgeS004G009082P02LogY ^ 2)) = q11EdgeS004G009082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 2 q11EdgeS004G009082P02LogP2 q11EdgeS004G009082P02LogP3 q11EdgeS004G009082P02LogP2_exact hBridge19
theorem q11EdgeS004G009082P02LogP4_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P02LogP4 := by
  have hBridge1 : q11EdgeS004G009082P02LogP4 = N3.frac (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801) (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601) := rfl
  have hBridge2 : q11EdgeS004G009082P02LogP3 = N3.frac (81917195661771868857381080556092513034996182800110054965880864207601) (62220803378937394959391554592174961634704329370534867769452590152177513201) := rfl
  have hBridge3 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt4 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge8 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge10 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge9.trans hBridge8
  have hInt11 : (62220803378937394959391554592174961634704329370534867769452590152177513201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81917195661771868857381080556092513034996182800110054965880864207601 : Int) * (43430186277500779429201 : Int) * (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 : Int) = (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801 : Int) * 62220803378937394959391554592174961634704329370534867769452590152177513201 * 3962584515325950013144401 := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogP3 * (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801) (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801 : Int) * 246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 = (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801 : Int) * 246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 := rfl
  have hBridge19 : (q11EdgeS004G009082P02LogP3 * (q11EdgeS004G009082P02LogY ^ 2)) = q11EdgeS004G009082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 3 q11EdgeS004G009082P02LogP3 q11EdgeS004G009082P02LogP4 q11EdgeS004G009082P02LogP3_exact hBridge19
theorem q11EdgeS004G009082P02LogP5_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P02LogP5 := by
  have hBridge1 : q11EdgeS004G009082P02LogP5 = N3.frac (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001) (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001) := rfl
  have hBridge2 : q11EdgeS004G009082P02LogP4 = N3.frac (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801) (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601) := rfl
  have hBridge3 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt4 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge8 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge10 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge9.trans hBridge8
  have hInt11 : (246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3557679066921230998839724224869318913951551447333338183828767779131647983999528019945556801 : Int) * (43430186277500779429201 : Int) * (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 : Int) = (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001 : Int) * 246555192000517870099743862090651393605339200484912198335300485595501065545253338391738206696737601 * 3962584515325950013144401 := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogP4 * (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001) (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001 : Int) * 976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 = (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001 : Int) * 976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 := rfl
  have hBridge19 : (q11EdgeS004G009082P02LogP4 * (q11EdgeS004G009082P02LogY ^ 2)) = q11EdgeS004G009082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 4 q11EdgeS004G009082P02LogP4 q11EdgeS004G009082P02LogP5 q11EdgeS004G009082P02LogP4_exact hBridge19
theorem q11EdgeS004G009082P02LogP6_exact : (q11EdgeS004G009082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P02LogP6 := by
  have hBridge1 : q11EdgeS004G009082P02LogP6 = N3.frac (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201) (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401) := rfl
  have hBridge2 : q11EdgeS004G009082P02LogP5 = N3.frac (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001) (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001) := rfl
  have hBridge3 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hInt4 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge8 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge10 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge9.trans hBridge8
  have hInt11 : (976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154510664591954223658169154293411180605649523205382123405084228228338733588247744503178249288795961554900903546001 : Int) * (43430186277500779429201 : Int) * (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 : Int) = (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201 : Int) * 976995785994468652111415645432521342669078279517874149413541805333184653986196520939621948893242313623352211888754419322001 * 3962584515325950013144401 := rfl
  have hBridge15 : (q11EdgeS004G009082P02LogP5 * (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201) (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201 : Int) * 3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 = (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201 : Int) * 3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 := rfl
  have hBridge19 : (q11EdgeS004G009082P02LogP5 * (q11EdgeS004G009082P02LogY ^ 2)) = q11EdgeS004G009082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02LogY ^ 2) 5 q11EdgeS004G009082P02LogP5 q11EdgeS004G009082P02LogP6 q11EdgeS004G009082P02LogP5_exact hBridge19
def q11EdgeS004G009082P02LogPositive : QI := ⟨((1293183657817 : Rat) / 1099511627776), ((323295914455 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082P02LogPositive_exact : logPos q11EdgeS004G009082P02LogArgument q11EdgeS004G009082P02LogK = q11EdgeS004G009082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P02LogArgument q11EdgeS004G009082P02LogK q11EdgeS004G009082P02LogDown q11EdgeS004G009082P02LogUp q11EdgeS004G009082P02LogY q11EdgeS004G009082P02LogH0 q11EdgeS004G009082P02LogP6 q11EdgeS004G009082P02LogPositive
    q11EdgeS004G009082P02LogDown_exact q11EdgeS004G009082P02LogUp_exact q11EdgeS004G009082P02LogY_exact q11EdgeS004G009082P02LogH0_exact q11EdgeS004G009082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P02LogDown = N3.frac (891112524425) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P02LogUp = N3.frac (445556262213) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082P02LogY = N3.frac (-208399103351) (1990624152201) := rfl
  have hBridge7 : q11EdgeS004G009082P02LogH0 = N3.frac (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604) (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795) := rfl
  have hBridge8 : q11EdgeS004G009082P02LogP6 = N3.frac (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201) (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (891112524425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891112524424 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1990624152201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990624152200 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-208399103351 : Int) * 1 < (0 : Int) * 1990624152201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208399103350 rfl
  have hBridge16 : q11EdgeS004G009082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082P02LogY) = N3.frac (208399103351) (1990624152201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-208399103351) (1990624152201))
  have hInt18 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-208399103351 : Int) * (125842223674726264798376253440667130564203467818328568831167379462631657317557003506515795363612605707665699141384651159649604 : Int) * (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) = (-26225406577508937864351006017765758688838049430864457907922367982612809595765977400588254639895470041598236528323091878264899824942223004 : Int) * 1990624152201 * 125381125869290143687631674497173572309198379204793849174737865017758697261561886853918150107966096914996867192390150479656795 := rfl
  have hBridge22 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0) = N3.frac (-26225406577508937864351006017765758688838049430864457907922367982612809595765977400588254639895470041598236528323091878264899824942223004) (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26225406577508937864351006017765758688838049430864457907922367982612809595765977400588254639895470041598236528323091878264899824942223004 : Int) * (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) = (-52450813155017875728702012035531517377676098861728915815844735965225619191531954801176509279790940083196473056646183756529799649884446008 : Int) * 1 * 249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) = N3.frac (-52450813155017875728702012035531517377676098861728915815844735965225619191531954801176509279790940083196473056646183756529799649884446008) (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7706558823049667359010133896243930592922043125291173349178865576697288447511007331280513903050442841596414657190487465107459757623213353626784162072819099498601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208399103351 : Int) * (6710426945089015891351032741439060926685607820884868438155258624481420312305391244296936097201228668383878529110450483330162537626175201 : Int) * (7706558823049667359010133896243930592922043125291173349178865576697288447511007331280513903050442841596414657190487465107459757623213353626784162072819099498601 : Int) = (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * 1990624152201 * 3871428373120387145796539134896835224778172612622234804494523374492790364395195215152337639679568690383709034001191978541421901695276704040529266401 := rfl
  have hBridge32 : ((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) = N3.frac (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551) (7706558823049667359010133896243930592922043125291173349178865576697288447511007331280513903050442841596414657190487465107459757623213353626784162072819099498601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1990624152201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-208399103351 : Int) * (-208399103351 : Int) * (3962584515325950013144401 : Int) = (43430186277500779429201 : Int) * 1990624152201 * 1990624152201 := rfl
  have hBridge37 : (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) = N3.frac (43430186277500779429201) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082P02LogY ^ 2) = (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogY) := pow_two q11EdgeS004G009082P02LogY
  have hBridge39 : (q11EdgeS004G009082P02LogY ^ 2) = N3.frac (43430186277500779429201) (3962584515325950013144401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3962584515325950013144401 - (43430186277500779429201 : Int) * 1) * (3962584515325950013144401 : Int) = (3919154329048449233715200 : Int) * 1 * 3962584515325950013144401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2)) = N3.frac (3919154329048449233715200) (3962584515325950013144401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7706558823049667359010133896243930592922043125291173349178865576697288447511007331280513903050442841596414657190487465107459757623213353626784162072819099498601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3962584515325950013144401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7622094432713242433165286402601241298754288272326840151759591188262904513095299549924378005416598693693481793427231862068140184572872001059448259813798261555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3919154329048449233715200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * 3962584515325950013144401 * (7622094432713242433165286402601241298754288272326840151759591188262904513095299549924378005416598693693481793427231862068140184572872001059448259813798261555200 : Int) = (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * 7706558823049667359010133896243930592922043125291173349178865576697288447511007331280513903050442841596414657190487465107459757623213353626784162072819099498601 * (3919154329048449233715200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))) = N3.frac (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551) (7622094432713242433165286402601241298754288272326840151759591188262904513095299549924378005416598693693481793427231862068140184572872001059448259813798261555200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7622094432713242433165286402601241298754288272326840151759591188262904513095299549924378005416598693693481793427231862068140184572872001059448259813798261555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * (3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 : Int) = (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * 1 * 7622094432713242433165286402601241298754288272326840151759591188262904513095299549924378005416598693693481793427231862068140184572872001059448259813798261555200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2)))) = N3.frac (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551) (3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G009082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((445556262213 : Int) * 1099511627776 - (891112524425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G009082P02LogUp - q11EdgeS004G009082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (891112524425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (891112524425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (891112524425 : Int) = (1 : Int) * 1099511627776 * (891112524425 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082P02LogUp - q11EdgeS004G009082P02LogDown) / q11EdgeS004G009082P02LogDown) = N3.frac (1) (891112524425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52450813155017875728702012035531517377676098861728915815844735965225619191531954801176509279790940083196473056646183756529799649884446008 : Int) * 3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 - (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * 249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795) * (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) = (-61668849431687577647689218789560162415917576442085784681479865253056590852115630261495866984746391577398233797035134816435745634944942888101943086611994773964907 : Int) * 249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 * 3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) = N3.frac (-61668849431687577647689218789560162415917576442085784681479865253056590852115630261495866984746391577398233797035134816435745634944942888101943086611994773964907) (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-61668849431687577647689218789560162415917576442085784681479865253056590852115630261495866984746391577398233797035134816435745634944942888101943086611994773964907 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200) * (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 : Int) = (6583025208474523246593244386860936475959569307685448048107686979845336636146906494631829506595527864902686918711896397710152278555779394342863109315311396635236896334797349761 : Int) * 293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogK : Rat) * L2.lo)) = N3.frac (6583025208474523246593244386860936475959569307685448048107686979845336636146906494631829506595527864902686918711896397710152278555779394342863109315311396635236896334797349761) (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52450813155017875728702012035531517377676098861728915815844735965225619191531954801176509279790940083196473056646183756529799649884446008 : Int) * 3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 + (1398446958458941024636545259303743718528739818148839593915155693867437610443401926994727675053281435106716007730318632369690445334385711916032198551 : Int) * 249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795) * (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) = (-61668849431472216816086541871766134445984799909432358749484943955593656875260044869487583087989203515440028456028700551245276565560010559520447686976925815388053 : Int) * 249586697385562561419877273815490135348740593438466064568442026057388682545490851363674704693716268287866640317422634457389621044323855795 * 3811047216356621216582643201300620649377144136163420075879795594131452256547649774962189002708299346846740896713615931034070092286436000529724129906899130777600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) = N3.frac (-61668849431472216816086541871766134445984799909432358749484943955593656875260044869487583087989203515440028456028700551245276565560010559520447686976925815388053) (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (891112524425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-61668849431472216816086541871766134445984799909432358749484943955593656875260044869487583087989203515440028456028700551245276565560010559520447686976925815388053 : Int) * 891112524425 + (1 : Int) * 293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200) * (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) = (-61668849431142908644990178893300230559022777324231681556697228698538235582023268663962567769807055462742335558032039057350295361385781733024896917700362846713749 : Int) * 293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 * 891112524425 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogUp - q11EdgeS004G009082P02LogDown) / q11EdgeS004G009082P02LogDown)) = N3.frac (-61668849431142908644990178893300230559022777324231681556697228698538235582023268663962567769807055462742335558032039057350295361385781733024896917700362846713749) (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-61668849431142908644990178893300230559022777324231681556697228698538235582023268663962567769807055462742335558032039057350295361385781733024896917700362846713749 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200) * (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 : Int) = (6583025208484911983380772256420774800015212888519920679653454129798940799541411997695594896275392255848122926124237970633809664794889540073001753784071754898877023822087969919 : Int) * 293450635659459833676863526500147790002040098484583345842744260748121823754169032672088553208539049707199049046948426689623397106055572040788758002831233069875200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogUp - q11EdgeS004G009082P02LogDown) / q11EdgeS004G009082P02LogDown)) + ((q11EdgeS004G009082P02LogK : Rat) * L2.hi)) = N3.frac (6583025208484911983380772256420774800015212888519920679653454129798940799541411997695594896275392255848122926124237970633809664794889540073001753784071754898877023822087969919) (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1293183657817 : Int) * 5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 ≤ (6583025208474523246593244386860936475959569307685448048107686979845336636146906494631829506595527864902686918711896397710152278555779394342863109315311396635236896334797349761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2640680300754440220433000172386163102244052855586302082976941016847145654733814100933720704885267465250343962129593545308898265300720710495661009138786040447202306807914561536 rfl
  have hInt115 : (6583025208474523246593244386860936475959569307685448048107686979845336636146906494631829506595527864902686918711896397710152278555779394342863109315311396635236896334797349761 : Int) * 1099511627776 < ((1293183657817 : Int)+1) * 5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2956446386475857510525242749445879401151792528717426895041710196762966034913269804707616751027113701345096884255378582407612452206747933470799371469414663552797693192085438463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogK : Rat) * L2.lo))) = N3.frac (1293183657817) 1099511627776 := root129_rdn_cert (1293183657817 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1293183657820 : Int)-1) * 5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 < (6583025208484911983380772256420774800015212888519920679653454129798940799541411997695594896275392255848122926124237970633809664794889540073001753784071754898877023822087969919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2868963822085025673219750646530529658048801612387570215095235161490341603670085020329693812415685240045546746366389412965415915787100424571580543238274161070272828707012870143 rfl
  have hInt119 : (6583025208484911983380772256420774800015212888519920679653454129798940799541411997695594896275392255848122926124237970633809664794889540073001753784071754898877023822087969919 : Int) * 1099511627776 ≤ (1293183657820 : Int) * 5597126687230297730958242921832042503395845384303728978018651213610111689647083905641337455912381166595440846384972127716510717507468643966460380608200704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2728162865145272057738492275301512845347043771916158762923416052119770085976998885311643643496695926549894100018582714751094801720368219394879837369926542929727171292987129856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogUp - q11EdgeS004G009082P02LogDown) / q11EdgeS004G009082P02LogDown)) + ((q11EdgeS004G009082P02LogK : Rat) * L2.hi))) = N3.frac (1293183657820) 1099511627776 := root129_rup_cert (1293183657820 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082P02LogPositive.lo = N3.frac (1293183657817) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G009082P02LogPositive.hi = N3.frac (323295914455) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1293183657817 : Int) * 1099511627776 = (1293183657817 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogK : Rat) * L2.lo))) = q11EdgeS004G009082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1293183657820 : Int) * 274877906944 = (323295914455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082P02LogY * q11EdgeS004G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P02LogY) * q11EdgeS004G009082P02LogP6) / ((1 : Rat) - (q11EdgeS004G009082P02LogY ^ 2))))) + ((q11EdgeS004G009082P02LogUp - q11EdgeS004G009082P02LogDown) / q11EdgeS004G009082P02LogDown)) + ((q11EdgeS004G009082P02LogK : Rat) * L2.hi))) = q11EdgeS004G009082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082P02LogValue : QI := ⟨((1293183657817 : Rat) / 1099511627776), ((323295914455 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082P02LogValue_exact : logI q11EdgeS004G009082P02LogArgument = q11EdgeS004G009082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P02LogArgument q11EdgeS004G009082P02LogK q11EdgeS004G009082P02LogPositive q11EdgeS004G009082P02LogValue q11EdgeS004G009082P02LogK_exact q11EdgeS004G009082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P02LogArgument = N3.frac (23865139434397823298901647633564663563561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (23865139434397823298901647633564663563561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23865139434397823298901647633564663563560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P02LogPositive.lo = N3.frac (1293183657817) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082P02LogPositive.hi = N3.frac (323295914455) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G009082P02LogValue.lo = N3.frac (1293183657817) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082P02LogValue.hi = N3.frac (323295914455) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1293183657817 : Int) * 1099511627776 = (1293183657817 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082P02LogPositive.lo = q11EdgeS004G009082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (323295914455 : Int) * 274877906944 = (323295914455 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G009082P02LogPositive.hi = q11EdgeS004G009082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P02AtanMagnitude : Rat := ((143947427719906382669 : Rat) / 56073857431250000000)
def q11EdgeS004G009082P02AtanReduced : Rat := ((56073857431250000000 : Rat) / 143947427719906382669)
def q11EdgeS004G009082P02AtanRatio : Rat := ((-31799712857406382669 : Rat) / 343968712871062765338)
def q11EdgeS004G009082P02AtanDown : Rat := ((-101649227789 : Rat) / 1099511627776)
def q11EdgeS004G009082P02AtanUp : Rat := ((-25412306947 : Rat) / 274877906944)
def q11EdgeS004G009082P02AtanIndex : Nat := 2
theorem q11EdgeS004G009082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P02AtanArgument = q11EdgeS004G009082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P02AtanArgument = N3.frac (143947427719906382669) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (143947427719906382669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143947427719906382669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P02AtanMagnitude = N3.frac (143947427719906382669) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143947427719906382669 : Int) * 56073857431250000000 = (143947427719906382669 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082P02AtanArgument = q11EdgeS004G009082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P02AtanMagnitude = q11EdgeS004G009082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P02AtanMagnitude = N3.frac (143947427719906382669) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (143947427719906382669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87873570288656382668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (143947427719906382669 : Int) = (56073857431250000000 : Int) * 1 * (143947427719906382669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P02AtanMagnitude) = N3.frac (56073857431250000000) (143947427719906382669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P02AtanReduced = N3.frac (56073857431250000000) (143947427719906382669) := rfl
  have hInt14 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 143947427719906382669 = (56073857431250000000 : Int) * 143947427719906382669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P02AtanMagnitude) = q11EdgeS004G009082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P02AtanIndex_exact : atIdx q11EdgeS004G009082P02AtanReduced = q11EdgeS004G009082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P02AtanReduced = N3.frac (56073857431250000000) (143947427719906382669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (143947427719906382669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143947427719906382668 rfl
  have hInt12 : (1 : Int) * 143947427719906382669 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304643431730093617331 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (143947427719906382669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143947427719906382668 rfl
  have hInt24 : (3 : Int) * 143947427719906382669 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16748576290280851993 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (143947427719906382669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143947427719906382668 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (56073857431250000000 : Int) * 8 < (5 : Int) * 143947427719906382669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271146279149531913344 rfl
  have hBridge37 : q11EdgeS004G009082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G009082P02AtanIndex]
theorem q11EdgeS004G009082P02AtanRatio_exact : (q11EdgeS004G009082P02AtanReduced - (q11EdgeS004G009082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P02AtanReduced * ((q11EdgeS004G009082P02AtanIndex : Rat) / 4)) = q11EdgeS004G009082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P02AtanReduced = N3.frac (56073857431250000000) (143947427719906382669) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G009082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287894855439812765338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 2 - (1 : Int) * 143947427719906382669) * (287894855439812765338 : Int) = (-31799712857406382669 : Int) * 143947427719906382669 * 2 := rfl
  have hBridge16 : (q11EdgeS004G009082P02AtanReduced - ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-31799712857406382669) (287894855439812765338) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (143947427719906382669 : Int) = (28036928715625000000 : Int) * 143947427719906382669 * 2 := rfl
  have hBridge22 : (q11EdgeS004G009082P02AtanReduced * ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (28036928715625000000) (143947427719906382669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 143947427719906382669 + (28036928715625000000 : Int) * 1) * (143947427719906382669 : Int) = (171984356435531382669 : Int) * 1 * 143947427719906382669 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P02AtanReduced * ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (171984356435531382669) (143947427719906382669) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (287894855439812765338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (143947427719906382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343968712871062765338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171984356435531382669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-31799712857406382669 : Int) * 143947427719906382669 * (343968712871062765338 : Int) = (-31799712857406382669 : Int) * 287894855439812765338 * (171984356435531382669 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P02AtanReduced - ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P02AtanReduced * ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-31799712857406382669) (343968712871062765338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P02AtanRatio = N3.frac (-31799712857406382669) (343968712871062765338) := rfl
  have hInt35 : (343968712871062765338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (343968712871062765338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-31799712857406382669 : Int) * 343968712871062765338 = (-31799712857406382669 : Int) * 343968712871062765338 := rfl
  have hBridge38 : ((q11EdgeS004G009082P02AtanReduced - ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P02AtanReduced * ((q11EdgeS004G009082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P02AtanDown_exact : rdn q11EdgeS004G009082P02AtanRatio = q11EdgeS004G009082P02AtanDown := by
  have hBridge1 : q11EdgeS004G009082P02AtanRatio = N3.frac (-31799712857406382669) (343968712871062765338) := rfl
  have hInt2 : 0 < (343968712871062765338 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-101649227789 : Int) * 343968712871062765338 ≤ (-31799712857406382669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263507234434470163538 rfl
  have hInt4 : (-31799712857406382669 : Int) * 1099511627776 < ((-101649227789 : Int)+1) * 343968712871062765338 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80461478436592601799 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P02AtanRatio) = N3.frac (-101649227789) 1099511627776 := root129_rdn_cert (-101649227789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101649227789 : Int) * 1099511627776 = (-101649227789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P02AtanRatio) = q11EdgeS004G009082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P02AtanUp_exact : rup q11EdgeS004G009082P02AtanRatio = q11EdgeS004G009082P02AtanUp := by
  have hBridge1 : q11EdgeS004G009082P02AtanRatio = N3.frac (-31799712857406382669) (343968712871062765338) := rfl
  have hInt2 : 0 < (343968712871062765338 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-101649227788 : Int)-1) * 343968712871062765338 < (-31799712857406382669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263507234434470163537 rfl
  have hInt4 : (-31799712857406382669 : Int) * 1099511627776 ≤ (-101649227788 : Int) * 343968712871062765338 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80461478436592601800 rfl
  have hBridge5 : (rup q11EdgeS004G009082P02AtanRatio) = N3.frac (-101649227788) 1099511627776 := root129_rup_cert (-101649227788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P02AtanUp = N3.frac (-25412306947) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101649227788 : Int) * 274877906944 = (-25412306947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P02AtanRatio) = q11EdgeS004G009082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P02AtanH0 : Rat := ((8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G009082P02AtanH1 : Rat := ((2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G009082P02AtanH2 : Rat := ((1216999333892245768928613499707814096831071739839626966978036754721676761693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G009082P02AtanH3 : Rat := ((143733557593533179164396232387297168968577687024815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G009082P02AtanH4 : Rat := ((13205190926170020833311247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P02AtanP1 : Rat := ((10332565510100009828521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082P02AtanP2 : Rat := ((106761910020508276309684199787220799825047441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082P02AtanP3 : Rat := ((1103124429270304448780718506020379778539282279868027371375099864761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082P02AtanP4 : Rat := ((11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082P02AtanP5 : Rat := ((117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082P02AtanP6 : Rat := ((1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082P02AtanH6_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 6 0 = q11EdgeS004G009082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P02AtanH5_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 5 1 = q11EdgeS004G009082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10332565510100009828521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH6)) = q11EdgeS004G009082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P02AtanDown ^ 2) 5 0 q11EdgeS004G009082P02AtanH6 q11EdgeS004G009082P02AtanH5 q11EdgeS004G009082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f342d2847558af0 : q11EdgeS004G009082P02AtanH4 = N3.frac (13205190926170020833311247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanH4_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 4 2 = q11EdgeS004G009082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH4 = N3.frac (13205190926170020833311247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f342d2847558af0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10332565510100009828521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10332565510100009828521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH5) = N3.frac (-10332565510100009828521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10332565510100009828521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205190926170020833311247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH5)) = N3.frac (13205190926170020833311247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205190926170020833311247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205190926170020833311247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH5)) = q11EdgeS004G009082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P02AtanDown ^ 2) 4 1 q11EdgeS004G009082P02AtanH5 q11EdgeS004G009082P02AtanH4 q11EdgeS004G009082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_59350bf7368b6362 : q11EdgeS004G009082P02AtanH3 = N3.frac (143733557593533179164396232387297168968577687024815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanH3_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 3 3 = q11EdgeS004G009082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH3 = N3.frac (143733557593533179164396232387297168968577687024815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59350bf7368b6362
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P02AtanH4 = N3.frac (13205190926170020833311247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f342d2847558af0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10332565510100009828521 : Int) * (13205190926170020833311247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-136443500318029962538366578802121425337090675687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH4) = N3.frac (-136443500318029962538366578802121425337090675687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-136443500318029962538366578802121425337090675687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143733557593533179164396232387297168968577687024815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH4)) = N3.frac (143733557593533179164396232387297168968577687024815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143733557593533179164396232387297168968577687024815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143733557593533179164396232387297168968577687024815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH4)) = q11EdgeS004G009082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P02AtanDown ^ 2) 3 2 q11EdgeS004G009082P02AtanH4 q11EdgeS004G009082P02AtanH3 q11EdgeS004G009082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40adf26293379ea8 : q11EdgeS004G009082P02AtanH2 = N3.frac (1216999333892245768928613499707814096831071739839626966978036754721676761693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanH2_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 2 4 = q11EdgeS004G009082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH2 = N3.frac (1216999333892245768928613499707814096831071739839626966978036754721676761693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40adf26293379ea8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P02AtanH3 = N3.frac (143733557593533179164396232387297168968577687024815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59350bf7368b6362
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10332565510100009828521 : Int) * (143733557593533179164396232387297168968577687024815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1485136399834914294522333661405686927474920139035394200047268554821748615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH3) = N3.frac (-1485136399834914294522333661405686927474920139035394200047268554821748615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1485136399834914294522333661405686927474920139035394200047268554821748615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216999333892245768928613499707814096831071739839626966978036754721676761693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH3)) = N3.frac (1216999333892245768928613499707814096831071739839626966978036754721676761693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216999333892245768928613499707814096831071739839626966978036754721676761693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216999333892245768928613499707814096831071739839626966978036754721676761693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH3)) = q11EdgeS004G009082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P02AtanDown ^ 2) 2 3 q11EdgeS004G009082P02AtanH3 q11EdgeS004G009082P02AtanH2 q11EdgeS004G009082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcd23eace001a532 : q11EdgeS004G009082P02AtanH1 = N3.frac (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanH1_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 1 5 = q11EdgeS004G009082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH1 = N3.frac (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcd23eace001a532
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P02AtanH2 = N3.frac (1216999333892245768928613499707814096831071739839626966978036754721676761693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40adf26293379ea8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10332565510100009828521 : Int) * (1216999333892245768928613499707814096831071739839626966978036754721676761693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12574725343189704583167956222043493440404596326830444504469181716357607742650531238448507511646053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH2) = N3.frac (-12574725343189704583167956222043493440404596326830444504469181716357607742650531238448507511646053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12574725343189704583167956222043493440404596326830444504469181716357607742650531238448507511646053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH2)) = N3.frac (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH2)) = q11EdgeS004G009082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P02AtanDown ^ 2) 1 4 q11EdgeS004G009082P02AtanH2 q11EdgeS004G009082P02AtanH1 q11EdgeS004G009082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b507e7a1da8b6e52 : q11EdgeS004G009082P02AtanH0 = N3.frac (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanH0_exact : hsum (-q11EdgeS004G009082P02AtanDown ^ 2) 0 6 = q11EdgeS004G009082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge8 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (-10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P02AtanH0 = N3.frac (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b507e7a1da8b6e52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P02AtanH1 = N3.frac (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcd23eace001a532
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10332565510100009828521 : Int) * (2454490301145461440583082114403789198925719126995103504784363875318306175533989304038072702900099227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25361181830490581528127683793336598162645599565474109539722428288924000995195154540520023332761938032350230673086154653267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH1) = N3.frac (-25361181830490581528127683793336598162645599565474109539722428288924000995195154540520023332761938032350230673086154653267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25361181830490581528127683793336598162645599565474109539722428288924000995195154540520023332761938032350230673086154653267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH1)) = N3.frac (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P02AtanDown ^ 2)) * q11EdgeS004G009082P02AtanH1)) = q11EdgeS004G009082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P02AtanDown ^ 2) 0 5 q11EdgeS004G009082P02AtanH1 q11EdgeS004G009082P02AtanH0 q11EdgeS004G009082P02AtanH1_exact hBridge33
theorem q11EdgeS004G009082P02AtanP0_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95e927f9ec56d44a : q11EdgeS004G009082P02AtanP1 = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanP1_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP1 = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95e927f9ec56d44a
  have hBridge2 : q11EdgeS004G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge10 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10332565510100009828521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02AtanP0 * (q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10332565510100009828521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10332565510100009828521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P02AtanP0 * (q11EdgeS004G009082P02AtanDown ^ 2)) = q11EdgeS004G009082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02AtanDown ^ 2) 0 q11EdgeS004G009082P02AtanP0 q11EdgeS004G009082P02AtanP1 q11EdgeS004G009082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8326884e0ecd0af5 : q11EdgeS004G009082P02AtanP2 = N3.frac (106761910020508276309684199787220799825047441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanP2_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP2 = N3.frac (106761910020508276309684199787220799825047441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8326884e0ecd0af5
  have hBridge2 : q11EdgeS004G009082P02AtanP1 = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95e927f9ec56d44a
  have hBridge3 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge10 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10332565510100009828521 : Int) * (10332565510100009828521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106761910020508276309684199787220799825047441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02AtanP1 * (q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (106761910020508276309684199787220799825047441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106761910020508276309684199787220799825047441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106761910020508276309684199787220799825047441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P02AtanP1 * (q11EdgeS004G009082P02AtanDown ^ 2)) = q11EdgeS004G009082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02AtanDown ^ 2) 1 q11EdgeS004G009082P02AtanP1 q11EdgeS004G009082P02AtanP2 q11EdgeS004G009082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49082a040d94a88a : q11EdgeS004G009082P02AtanP3 = N3.frac (1103124429270304448780718506020379778539282279868027371375099864761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanP3_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP3 = N3.frac (1103124429270304448780718506020379778539282279868027371375099864761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_49082a040d94a88a
  have hBridge2 : q11EdgeS004G009082P02AtanP2 = N3.frac (106761910020508276309684199787220799825047441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8326884e0ecd0af5
  have hBridge3 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge10 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106761910020508276309684199787220799825047441 : Int) * (10332565510100009828521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1103124429270304448780718506020379778539282279868027371375099864761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02AtanP2 * (q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (1103124429270304448780718506020379778539282279868027371375099864761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1103124429270304448780718506020379778539282279868027371375099864761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1103124429270304448780718506020379778539282279868027371375099864761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P02AtanP2 * (q11EdgeS004G009082P02AtanDown ^ 2)) = q11EdgeS004G009082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02AtanDown ^ 2) 2 q11EdgeS004G009082P02AtanP2 q11EdgeS004G009082P02AtanP3 q11EdgeS004G009082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dcee11c3ee59a1c5 : q11EdgeS004G009082P02AtanP4 = N3.frac (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanP4_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP4 = N3.frac (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcee11c3ee59a1c5
  have hBridge2 : q11EdgeS004G009082P02AtanP3 = N3.frac (1103124429270304448780718506020379778539282279868027371375099864761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_49082a040d94a88a
  have hBridge3 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge10 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1103124429270304448780718506020379778539282279868027371375099864761 : Int) * (10332565510100009828521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02AtanP3 * (q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P02AtanP3 * (q11EdgeS004G009082P02AtanDown ^ 2)) = q11EdgeS004G009082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02AtanDown ^ 2) 3 q11EdgeS004G009082P02AtanP3 q11EdgeS004G009082P02AtanP4 q11EdgeS004G009082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56c8b4180ff032bc : q11EdgeS004G009082P02AtanP5 = N3.frac (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanP5_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP5 = N3.frac (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56c8b4180ff032bc
  have hBridge2 : q11EdgeS004G009082P02AtanP4 = N3.frac (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcee11c3ee59a1c5
  have hBridge3 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge10 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11398105431227105499679862729404926542154695752901556545878333483356931114553997900648481 : Int) * (10332565510100009828521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02AtanP4 * (q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P02AtanP4 * (q11EdgeS004G009082P02AtanDown ^ 2)) = q11EdgeS004G009082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02AtanDown ^ 2) 4 q11EdgeS004G009082P02AtanP4 q11EdgeS004G009082P02AtanP5 q11EdgeS004G009082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c47aa381cd7d18ee : q11EdgeS004G009082P02AtanP6 = N3.frac (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanP6_exact : (q11EdgeS004G009082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P02AtanP6 = N3.frac (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c47aa381cd7d18ee
  have hBridge2 : q11EdgeS004G009082P02AtanP5 = N3.frac (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56c8b4180ff032bc
  have hBridge3 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101649227789 : Int) * (-101649227789 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332565510100009828521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P02AtanDown ^ 2) = (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanDown) := pow_two q11EdgeS004G009082P02AtanDown
  have hBridge10 : (q11EdgeS004G009082P02AtanDown ^ 2) = N3.frac (10332565510100009828521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117771671059180789832764767259013965905515776148827598191359812864759262654686277029056256151929158579509126601 : Int) * (10332565510100009828521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P02AtanP5 * (q11EdgeS004G009082P02AtanDown ^ 2)) = N3.frac (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P02AtanP5 * (q11EdgeS004G009082P02AtanDown ^ 2)) = q11EdgeS004G009082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P02AtanDown ^ 2) 5 q11EdgeS004G009082P02AtanP5 q11EdgeS004G009082P02AtanP6 q11EdgeS004G009082P02AtanP5_exact hBridge19
def q11EdgeS004G009082P02AtanSeries : QI := ⟨((-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021 : Rat) / (45045 * 2 ^ 520)), ((-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G009082P02AtanShifted : QI := ⟨((5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G009082P02AtanPositive : QI := ⟨((3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082P02AtanValue : QI := ⟨((10302218731 : Rat) / 8589934592), ((659341998785 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9549e5ca99aba0d8 : q11EdgeS004G009082P02AtanSeries.lo = N3.frac (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0250ea177624c02 : q11EdgeS004G009082P02AtanSeries.hi = N3.frac (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanSeries_exact : atser q11EdgeS004G009082P02AtanRatio = q11EdgeS004G009082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P02AtanRatio q11EdgeS004G009082P02AtanDown q11EdgeS004G009082P02AtanUp q11EdgeS004G009082P02AtanH0 q11EdgeS004G009082P02AtanP6 q11EdgeS004G009082P02AtanSeries
    q11EdgeS004G009082P02AtanDown_exact q11EdgeS004G009082P02AtanUp_exact q11EdgeS004G009082P02AtanH0_exact q11EdgeS004G009082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P02AtanDown = N3.frac (-101649227789) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P02AtanUp = N3.frac (-25412306947) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G009082P02AtanH0 = N3.frac (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b507e7a1da8b6e52
  have hBridge7 : q11EdgeS004G009082P02AtanP6 = N3.frac (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c47aa381cd7d18ee
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-101649227789 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101649227788 rfl
  have hBridge11 : q11EdgeS004G009082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-101649227789 : Int) * (8922134645740647681629632247197099546389784972587785362418512242124420009293159584851201125782915647893054260212483909894573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-906928096969019914806365239027637928571083825261304915103519270850190290804149875520068416904960833657253590407275656498370801851889097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanH0) = N3.frac (-906928096969019914806365239027637928571083825261304915103519270850190290804149875520068416904960833657253590407275656498370801851889097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082P02AtanDown) = N3.frac (101649227789) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-101649227789) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (101649227789 : Int) * (1216883506452934922507844191357577085364552689318011441268887252276776036387257689522773513967876361414173280720592655205720489587121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) = N3.frac (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) / (13 : Rat)) = N3.frac (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-906928096969019914806365239027637928571083825261304915103519270850190290804149875520068416904960833657253590407275656498370801851889097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanH0) - (((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) / (13 : Rat))) = N3.frac (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-906928096969019914806365239027637928571083825261304915103519270850190290804149875520068416904960833657253590407275656498370801851889097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (123695268740111433345592917346626858301348114422579092054049315505240316197264909499342243624376637489977789985084964872086618701905865089705469 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14253314308477079112496403818161846998307989858343640381759231571038335963763498371800203744351986234035642466812607028282361733368526622396229605342045839069851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanH0) + (((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) / (13 : Rat))) = N3.frac (-14253314308477079112496403818161846998307989858343640381759231571038335963763498371800203744351986234035642466812607028282361733368526622396229605342045839069851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25412306947 : Int) * 1099511627776 - (-101649227789 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G009082P02AtanUp - q11EdgeS004G009082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14253314308477079112496403818161846998307989858343640381759231571038335963763498371800203744351986234035642466812607028282361733368526622396229605342045839069851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanH0) + (((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P02AtanUp - q11EdgeS004G009082P02AtanDown)) = N3.frac (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082P02AtanSeries.lo = N3.frac (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9549e5ca99aba0d8
  have hBridge53 : q11EdgeS004G009082P02AtanSeries.hi = N3.frac (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0250ea177624c02
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanH0) - (((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) / (13 : Rat))) = q11EdgeS004G009082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082P02AtanDown * q11EdgeS004G009082P02AtanH0) + (((-q11EdgeS004G009082P02AtanDown) * q11EdgeS004G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P02AtanUp - q11EdgeS004G009082P02AtanDown)) = q11EdgeS004G009082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8e9ad78fcefc9020 : q11EdgeS004G009082P02AtanShifted.lo = N3.frac (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f56d74c2f3084d36 : q11EdgeS004G009082P02AtanShifted.hi = N3.frac (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanShifted_exact : atanS q11EdgeS004G009082P02AtanReduced = q11EdgeS004G009082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P02AtanReduced q11EdgeS004G009082P02AtanRatio q11EdgeS004G009082P02AtanIndex q11EdgeS004G009082P02AtanSeries q11EdgeS004G009082P02AtanShifted
    q11EdgeS004G009082P02AtanIndex_exact q11EdgeS004G009082P02AtanRatio_exact q11EdgeS004G009082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P02AtanSeries.lo = N3.frac (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9549e5ca99aba0d8
  have hBridge9 : q11EdgeS004G009082P02AtanSeries.hi = N3.frac (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0250ea177624c02
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14253314308477936320708772790394931957225201982471668724192180044146270525519949687191450790174816675783959396910412574366958372175090182663833812987117497970021 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G009082P02AtanSeries.lo) = N3.frac (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14253314308336459949047419948099262951091956682101194778422887945547885238517173501825067401993667045623147470971712624169997972040201168331756064530423998091931 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G009082P02AtanSeries.hi) = N3.frac (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P02AtanShifted.lo = N3.frac (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e9ad78fcefc9020
  have hBridge21 : q11EdgeS004G009082P02AtanShifted.hi = N3.frac (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56d74c2f3084d36
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G009082P02AtanSeries.lo) = q11EdgeS004G009082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G009082P02AtanSeries.hi) = q11EdgeS004G009082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_90cefa585b9ca960 : q11EdgeS004G009082P02AtanPositive.lo = N3.frac (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1fd1f5299681746 : q11EdgeS004G009082P02AtanPositive.hi = N3.frac (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P02AtanPositive_exact : atanP q11EdgeS004G009082P02AtanMagnitude = q11EdgeS004G009082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P02AtanMagnitude q11EdgeS004G009082P02AtanReduced q11EdgeS004G009082P02AtanShifted q11EdgeS004G009082P02AtanPositive
    q11EdgeS004G009082P02AtanReduced_exact q11EdgeS004G009082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P02AtanMagnitude = N3.frac (143947427719906382669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (143947427719906382669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87873570288656382668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P02AtanShifted.lo = N3.frac (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e9ad78fcefc9020
  have hBridge24 : q11EdgeS004G009082P02AtanShifted.hi = N3.frac (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56d74c2f3084d36
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1095435289974352446180937703247597087332652081554612985906107603697346853405638430181928112406752542269720961239115580295070520735616645251343934353539049030719453038187595281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P02AtanShifted.hi) = N3.frac (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5477176449858269992686765805094877005472872189740439290139092576749953825449721635789526256105606493907547383991989648414874721644906456813472942066517922957747016992220225963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P02AtanShifted.lo) = N3.frac (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P02AtanPositive.lo = N3.frac (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cefa585b9ca960
  have hBridge46 : q11EdgeS004G009082P02AtanPositive.hi = N3.frac (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1fd1f5299681746
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P02AtanShifted.hi) = q11EdgeS004G009082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P02AtanShifted.lo) = q11EdgeS004G009082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P02AtanValue_exact : atanI q11EdgeS004G009082P02AtanArgument = q11EdgeS004G009082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P02AtanArgument q11EdgeS004G009082P02AtanMagnitude q11EdgeS004G009082P02AtanPositive q11EdgeS004G009082P02AtanValue
    q11EdgeS004G009082P02AtanMagnitude_exact q11EdgeS004G009082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P02AtanArgument = N3.frac (143947427719906382669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (143947427719906382669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143947427719906382669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P02AtanPositive.lo = N3.frac (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cefa585b9ca960
  have hBridge10 : q11EdgeS004G009082P02AtanPositive.hi = N3.frac (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1fd1f5299681746
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1318683997568 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 850826235423471938571803310125567993427416284427580322447670453985762148430585429588982739669322142241032709990383903033420191613522298578158405427278590394081172486331826176 rfl
  have hInt13 : (3536839305717746939813656022325482604053234481231772325671448861637176577431301900339793077133224928027614403960455038586975322356329773830076820042183939797977530908241607151 : Int) * 1099511627776 < ((1318683997568 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2098171363230162272123079287746416082804556534852616746397826739532044788750385876905355286507084912936201103740134964938783634808665852023585265077990248005918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P02AtanPositive.lo) = N3.frac (1318683997568) 1099511627776 := root129_rdn_cert (1318683997568 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1318683997570 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4344016070240374935782120849361641391887451501372082639077632047013376879706260814263581163905098139292704936024849989843955521179906301800133557582725255805000089241839992831 rfl
  have hInt17 : (17684196528602226937359927762736862306723932689138286869654489070404668255456117446657024865023805140241487892660273622374785339158088610292935925572651724950781494502557507157 : Int) * 1099511627776 ≤ (1318683997570 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10400971923027796117692292139998278989272412595028902705149853920575657806198595718208108966976937136593464132627744350017063610931034451208584794943618936194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G009082P02AtanPositive.hi) = N3.frac (1318683997570) 1099511627776 := root129_rup_cert (1318683997570 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P02AtanValue.lo = N3.frac (10302218731) (8589934592) := rfl
  have hBridge20 : q11EdgeS004G009082P02AtanValue.hi = N3.frac (659341998785) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1318683997568 : Int) * 8589934592 = (10302218731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P02AtanPositive.lo) = q11EdgeS004G009082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1318683997570 : Int) * 549755813888 = (659341998785 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P02AtanPositive.hi) = q11EdgeS004G009082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P02 : EV := ⟨⟨((101947457101 : Rat) / 1099511627776), ((50973728553 : Rat) / 549755813888)⟩, ⟨((1293183657817 : Rat) / 2199023255552), ((323295914455 : Rat) / 549755813888)⟩, ⟨((10302218731 : Rat) / 8589934592), ((659341998785 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G009082P02AtU_exact : edge q11EdgeS004G009082P02U q11EdgeS004G009082Y = q11EdgeS004G009082P02 := by
  refine q11Edge082_exact q11EdgeS004G009082P02U q11EdgeS004G009082Y q11EdgeS004G009082P02LogArgument q11EdgeS004G009082P02AtanArgument q11EdgeS004G009082P02LogValue q11EdgeS004G009082P02AtanValue q11EdgeS004G009082P02
    q11EdgeS004G009082P02LogArgument_exact q11EdgeS004G009082P02AtanArgument_exact q11EdgeS004G009082P02LogValue_exact q11EdgeS004G009082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P02U = N3.frac (143947427719906382669) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (143947427719906382669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143947427719906382669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P02LogValue.lo = N3.frac (1293183657817) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082P02LogValue.hi = N3.frac (323295914455) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1293183657817 : Int) * (2199023255552 : Int) = (1293183657817 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) = N3.frac (1293183657817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (323295914455 : Int) * (549755813888 : Int) = (323295914455 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) = N3.frac (323295914455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P02AtanValue.lo = N3.frac (10302218731) (8589934592) := rfl
  have hBridge37 : q11EdgeS004G009082P02AtanValue.hi = N3.frac (659341998785) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1293183657817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-905839597735 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) - (1 : Rat)) = N3.frac (-905839597735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (143947427719906382669 : Int) * (-905839597735 : Int) * (37735095178461783447109107712000 : Int) = (-26078656004157597185749187130943 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) - (1 : Rat))) = N3.frac (-26078656004157597185749187130943) (37735095178461783447109107712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9212669721304146349391872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (10302218731 : Int) * (9212669721304146349391872 : Int) = (7221064304345591184296875 : Int) * 17159934567854081 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.lo) = N3.frac (7221064304345591184296875) (9212669721304146349391872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9212669721304146349391872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-26078656004157597185749187130943 : Int) * 9212669721304146349391872 + (7221064304345591184296875 : Int) * 37735095178461783447109107712000) * (37735095178461783447109107712000 : Int) = (3498823386441944305130812869057 : Int) * 37735095178461783447109107712000 * 9212669721304146349391872 := rfl
  have hBridge57 : ((q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.lo)) = N3.frac (3498823386441944305130812869057) (37735095178461783447109107712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((323295914455 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-226459899433 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) - (1 : Rat)) = N3.frac (-226459899433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (143947427719906382669 : Int) * (-226459899433 : Int) * (47168868973077229308886384640000 : Int) = (-32598320005089035911396554126677 : Int) * 85799672839270405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) - (1 : Rat))) = N3.frac (-32598320005089035911396554126677) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (659341998785 : Int) * (589610862163465366361079808 : Int) = (462148115478818759012890625 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.hi) = N3.frac (462148115478818759012890625) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32598320005089035911396554126677 : Int) * 589610862163465366361079808 + (462148115478818759012890625 : Int) * 47168868973077229308886384640000) * (47168868973077229308886384640000 : Int) = (4373529233216464809634695873323 : Int) * 47168868973077229308886384640000 * 589610862163465366361079808 := rfl
  have hBridge77 : ((q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.hi)) = N3.frac (4373529233216464809634695873323) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37735095178461783447109107712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (101947457101 : Int) * 37735095178461783447109107712000 ≤ (3498823386441944305130812869057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19134264714605625335402549215232 rfl
  have hInt80 : (3498823386441944305130812869057 : Int) * 1099511627776 < ((101947457101 : Int)+1) * 37735095178461783447109107712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18600830463856158111706558496767 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.lo))) = N3.frac (101947457101) 1099511627776 := root129_rdn_cert (101947457101 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47168868973077229308886384640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((101947457106 : Int)-1) * 47168868973077229308886384640000 < (4373529233216464809634695873323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15600116185722934199150757019647 rfl
  have hInt84 : (4373529233216464809634695873323 : Int) * 1099511627776 ≤ (101947457106 : Int) * 47168868973077229308886384640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31568752787354295109735627620352 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.hi))) = N3.frac (101947457106) 1099511627776 := root129_rup_cert (101947457106 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P02.g.lo = N3.frac (101947457101) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (101947457101 : Int) * 1099511627776 = (101947457101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.lo))) = q11EdgeS004G009082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P02.g.hi = N3.frac (50973728553) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (101947457106 : Int) * 549755813888 = (50973728553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P02AtanValue.hi))) = q11EdgeS004G009082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P02.l.lo = N3.frac (1293183657817) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1293183657817 : Int) * 2199023255552 = (1293183657817 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.lo) = q11EdgeS004G009082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P02.l.hi = N3.frac (323295914455) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (323295914455 : Int) * 549755813888 = (323295914455 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P02LogValue.hi) = q11EdgeS004G009082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P02.a.lo = N3.frac (10302218731) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10302218731 : Int) * 8589934592 = (10302218731 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS004G009082P02AtanValue.lo = q11EdgeS004G009082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P02.a.hi = N3.frac (659341998785) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (659341998785 : Int) * 549755813888 = (659341998785 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G009082P02AtanValue.hi = q11EdgeS004G009082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P02_exact : edge (q11EdgeS004G009082X - pinnedEdge 2) q11EdgeS004G009082Y = q11EdgeS004G009082P02 := by
  rw [q11EdgeS004G009082P02U_exact]
  exact q11EdgeS004G009082P02AtU_exact

end Li2Lean.P0.Q11Data
end
