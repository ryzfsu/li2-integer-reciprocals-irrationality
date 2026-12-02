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
def q11EdgeS004G009082F01U : Rat := ((315546773398447192669 : Rat) / 85799672839270405000)
def q11EdgeS004G009082F01LogArgument : Rat := ((102714043689391131722461142119807207343561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082F01AtanArgument : Rat := ((315546773398447192669 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082F01U_exact : q11EdgeS004G009082X + frequencyEdge 1 = q11EdgeS004G009082F01U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 2 + (3 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (315546773398447192669 : Int) * 85799672839270405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G009082X + frequencyEdge 1) = N3.frac (315546773398447192669) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082F01U = N3.frac (315546773398447192669) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315546773398447192669 : Int) * 85799672839270405000 = (315546773398447192669 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X + frequencyEdge 1) = q11EdgeS004G009082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082F01LogArgument_exact : q11EdgeS004G009082F01U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082F01LogArgument := by
  have hBridge1 : q11EdgeS004G009082F01U = N3.frac (315546773398447192669) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315546773398447192669 : Int) * (315546773398447192669 : Int) * (7361583859325835640989132708864025000000 : Int) = (99569766202170980873984579619807207343561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082F01U * q11EdgeS004G009082F01U) = N3.frac (99569766202170980873984579619807207343561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01U ^ 2) = (q11EdgeS004G009082F01U * q11EdgeS004G009082F01U) := pow_two q11EdgeS004G009082F01U
  have hBridge8 : (q11EdgeS004G009082F01U ^ 2) = N3.frac (99569766202170980873984579619807207343561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((99569766202170980873984579619807207343561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (102714043689391131722461142119807207343561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082F01U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (102714043689391131722461142119807207343561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082F01LogArgument = N3.frac (102714043689391131722461142119807207343561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102714043689391131722461142119807207343561 : Int) * 7361583859325835640989132708864025000000 = (102714043689391131722461142119807207343561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082F01U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082F01AtanArgument_exact : q11EdgeS004G009082F01U / q11EdgeS004G009082Y = q11EdgeS004G009082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G009082F01U = N3.frac (315546773398447192669) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (315546773398447192669 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (315546773398447192669 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082F01U / q11EdgeS004G009082Y) = N3.frac (315546773398447192669) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082F01AtanArgument = N3.frac (315546773398447192669) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (315546773398447192669 : Int) * 56073857431250000000 = (315546773398447192669 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082F01U / q11EdgeS004G009082Y) = q11EdgeS004G009082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082F01LogK : Int := 4
def q11EdgeS004G009082F01LogDown : Rat := ((119852865067 : Rat) / 137438953472)
def q11EdgeS004G009082F01LogUp : Rat := ((958822920537 : Rat) / 1099511627776)
def q11EdgeS004G009082F01LogY : Rat := ((-17586088405 : Rat) / 257291818539)
theorem q11EdgeS004G009082F01LogK_exact : logRed q11EdgeS004G009082F01LogArgument = q11EdgeS004G009082F01LogK := by
  have hBridge1 : q11EdgeS004G009082F01LogArgument = N3.frac (102714043689391131722461142119807207343561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (387309382029149265851238389767441474041 : Int) * 102714043689391131722461142119807207343561 + (-5404015432990844547729149226009991614950 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082F01LogArgument.num = (102714043689391131722461142119807207343561 : Int) ∧ q11EdgeS004G009082F01LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (387309382029149265851238389767441474041) (-5404015432990844547729149226009991614950) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 102714043689391131722461142119807207343561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (102714043689391131722461142119807207343561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 102714043689391131722461142119807207343561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117785341749213370255826123341824400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102714043689391131722461142119807207343561 : Int) * 1 * (117785341749213370255826123341824400000000 : Int) = (102714043689391131722461142119807207343561 : Int) * 7361583859325835640989132708864025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082F01LogArgument / pow2z (4 : Int)) = N3.frac (102714043689391131722461142119807207343561) (117785341749213370255826123341824400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (117785341749213370255826123341824400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117785341749213370255826123341824399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (102714043689391131722461142119807207343561 : Int) * 3 ≤ (4 : Int) * 117785341749213370255826123341824400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162999235928680085855921067007875977969317 rfl
  have hBridge42 : (q11EdgeS004G009082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (117785341749213370255826123341824400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117785341749213370255826123341824399999999 rfl
  have hInt45 : (2 : Int) * 117785341749213370255826123341824400000000 ≤ (102714043689391131722461142119807207343561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72571447569746654655731179675772822030683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G009082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 102714043689391131722461142119807207343561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G009082F01LogDown_exact : rdn (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK) = q11EdgeS004G009082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogArgument = N3.frac (102714043689391131722461142119807207343561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (117785341749213370255826123341824400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102714043689391131722461142119807207343561 : Int) * 1 * (117785341749213370255826123341824400000000 : Int) = (102714043689391131722461142119807207343561 : Int) * 7361583859325835640989132708864025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK) = N3.frac (102714043689391131722461142119807207343561) (117785341749213370255826123341824400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (117785341749213370255826123341824400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (958822920536 : Int) * 117785341749213370255826123341824400000000 ≤ (102714043689391131722461142119807207343561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66009233191363981046266311149617582350336 rfl
  have hInt18 : (102714043689391131722461142119807207343561 : Int) * 1099511627776 < ((958822920536 : Int)+1) * 117785341749213370255826123341824400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51776108557849389209559812192206817649663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK)) = N3.frac (958822920536) 1099511627776 := root129_rdn_cert (958822920536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F01LogDown = N3.frac (119852865067) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (958822920536 : Int) * 137438953472 = (119852865067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK)) = q11EdgeS004G009082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F01LogUp_exact : rup (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK) = q11EdgeS004G009082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogArgument = N3.frac (102714043689391131722461142119807207343561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (117785341749213370255826123341824400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102714043689391131722461142119807207343561 : Int) * 1 * (117785341749213370255826123341824400000000 : Int) = (102714043689391131722461142119807207343561 : Int) * 7361583859325835640989132708864025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK) = N3.frac (102714043689391131722461142119807207343561) (117785341749213370255826123341824400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (117785341749213370255826123341824400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((958822920537 : Int)-1) * 117785341749213370255826123341824400000000 < (102714043689391131722461142119807207343561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66009233191363981046266311149617582350335 rfl
  have hInt18 : (102714043689391131722461142119807207343561 : Int) * 1099511627776 ≤ (958822920537 : Int) * 117785341749213370255826123341824400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51776108557849389209559812192206817649664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK)) = N3.frac (958822920537) 1099511627776 := root129_rup_cert (958822920537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F01LogUp = N3.frac (958822920537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (958822920537 : Int) * 1099511627776 = (958822920537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082F01LogArgument / pow2z q11EdgeS004G009082F01LogK)) = q11EdgeS004G009082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F01LogY_exact : logCoordinate q11EdgeS004G009082F01LogDown = q11EdgeS004G009082F01LogY := by
  have hBridge1 : q11EdgeS004G009082F01LogDown = N3.frac (119852865067) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((119852865067 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-17586088405 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082F01LogDown - (1 : Rat)) = N3.frac (-17586088405) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((119852865067 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (257291818539 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082F01LogDown + (1 : Rat)) = N3.frac (257291818539) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17586088405 : Int) * 137438953472 * (257291818539 : Int) = (-17586088405 : Int) * 137438953472 * (257291818539 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082F01LogDown - (1 : Rat)) / (q11EdgeS004G009082F01LogDown + (1 : Rat))) = N3.frac (-17586088405) (257291818539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082F01LogDown = ((q11EdgeS004G009082F01LogDown - (1 : Rat)) / (q11EdgeS004G009082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082F01LogDown = N3.frac (-17586088405) (257291818539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt23 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17586088405 : Int) * 257291818539 = (-17586088405 : Int) * 257291818539 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082F01LogDown = q11EdgeS004G009082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082F01LogH0 : Rat := ((1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004 : Rat) / 1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179)
def q11EdgeS004G009082F01LogH1 : Rat := ((7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153 : Rat) / 23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699)
def q11EdgeS004G009082F01LogH2 : Rat := ((355760837967634107117220491109268154158897896279480214300707083254944 : Rat) / 1772866523691254954096747934876981480532902386916279812131835125339095)
def q11EdgeS004G009082F01LogH3 : Rat := ((767957634945791472569379442319995319274033977 : Rat) / 5356166661877048062667317091432486394391601539)
def q11EdgeS004G009082F01LogH4 : Rat := ((9024361892674802765876 : Rat) / 80909986528684749448859)
def q11EdgeS004G009082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F01LogP1 : Rat := ((309270505388475444025 : Rat) / 66199079887105704094521)
def q11EdgeS004G009082F01LogP2 : Rat := ((95648245503243018658335135860420908200625 : Rat) / 4382318177899402960364168529353852504502219441)
def q11EdgeS004G009082F01LogP3 : Rat := ((29581181226308942160272271177574085462401647802256560657515625 : Rat) / 290105431149478083397649662070778787723565845131754878348845747782761)
def q11EdgeS004G009082F01LogP4 : Rat := ((9148586867848648339597556562125095346473418600975804226986272187538353375250390625 : Rat) / 19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481)
def q11EdgeS004G009082F01LogP5 : Rat := ((2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625 : Rat) / 1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601)
def q11EdgeS004G009082F01LogP6 : Rat := ((875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625 : Rat) / 84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121)
theorem q11EdgeS004G009082F01LogH6_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 6 0 = q11EdgeS004G009082F01LogH6 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082F01LogH5_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 5 1 = q11EdgeS004G009082F01LogH5 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309270505388475444025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 66199079887105704094521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH6)) = q11EdgeS004G009082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 5 0 q11EdgeS004G009082F01LogH6 q11EdgeS004G009082F01LogH5 q11EdgeS004G009082F01LogH6_exact hBridge32
theorem q11EdgeS004G009082F01LogH4_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 4 2 = q11EdgeS004G009082F01LogH4 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH4 = N3.frac (9024361892674802765876) (80909986528684749448859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (728189878758162745039731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309270505388475444025 : Int) * (1 : Int) * (728189878758162745039731 : Int) = (309270505388475444025 : Int) * 66199079887105704094521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH5) = N3.frac (309270505388475444025) (728189878758162745039731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (728189878758162745039731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80909986528684749448859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 728189878758162745039731 + (309270505388475444025 : Int) * 9) * (80909986528684749448859 : Int) = (9024361892674802765876 : Int) * 9 * 728189878758162745039731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH5)) = N3.frac (9024361892674802765876) (80909986528684749448859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80909986528684749448859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80909986528684749448859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9024361892674802765876 : Int) * 80909986528684749448859 = (9024361892674802765876 : Int) * 80909986528684749448859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH5)) = q11EdgeS004G009082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 4 1 q11EdgeS004G009082F01LogH5 q11EdgeS004G009082F01LogH4 q11EdgeS004G009082F01LogH5_exact hBridge32
theorem q11EdgeS004G009082F01LogH3_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 3 3 = q11EdgeS004G009082F01LogH3 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH3 = N3.frac (767957634945791472569379442319995319274033977) (5356166661877048062667317091432486394391601539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F01LogH4 = N3.frac (9024361892674802765876) (80909986528684749448859) := rfl
  have hInt19 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80909986528684749448859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5356166661877048062667317091432486394391601539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309270505388475444025 : Int) * (9024361892674802765876 : Int) * (5356166661877048062667317091432486394391601539 : Int) = (2790968963356035045477000686782977218090900 : Int) * 66199079887105704094521 * 80909986528684749448859 := rfl
  have hBridge23 : ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH4) = N3.frac (2790968963356035045477000686782977218090900) (5356166661877048062667317091432486394391601539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5356166661877048062667317091432486394391601539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5356166661877048062667317091432486394391601539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5356166661877048062667317091432486394391601539 + (2790968963356035045477000686782977218090900 : Int) * 7) * (5356166661877048062667317091432486394391601539 : Int) = (767957634945791472569379442319995319274033977 : Int) * 7 * 5356166661877048062667317091432486394391601539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH4)) = N3.frac (767957634945791472569379442319995319274033977) (5356166661877048062667317091432486394391601539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5356166661877048062667317091432486394391601539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5356166661877048062667317091432486394391601539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (767957634945791472569379442319995319274033977 : Int) * 5356166661877048062667317091432486394391601539 = (767957634945791472569379442319995319274033977 : Int) * 5356166661877048062667317091432486394391601539 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH4)) = q11EdgeS004G009082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 3 2 q11EdgeS004G009082F01LogH4 q11EdgeS004G009082F01LogH3 q11EdgeS004G009082F01LogH4_exact hBridge32
theorem q11EdgeS004G009082F01LogH2_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 2 4 = q11EdgeS004G009082F01LogH2 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH2 = N3.frac (355760837967634107117220491109268154158897896279480214300707083254944) (1772866523691254954096747934876981480532902386916279812131835125339095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F01LogH3 = N3.frac (767957634945791472569379442319995319274033977) (5356166661877048062667317091432486394391601539) := rfl
  have hInt19 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5356166661877048062667317091432486394391601539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354573304738250990819349586975396296106580477383255962426367025067819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309270505388475444025 : Int) * (767957634945791472569379442319995319274033977 : Int) * (354573304738250990819349586975396296106580477383255962426367025067819 : Int) = (237506645876623259574180826774371610463483779244850374868011637425 : Int) * 66199079887105704094521 * 5356166661877048062667317091432486394391601539 := rfl
  have hBridge23 : ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH3) = N3.frac (237506645876623259574180826774371610463483779244850374868011637425) (354573304738250990819349586975396296106580477383255962426367025067819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354573304738250990819349586975396296106580477383255962426367025067819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1772866523691254954096747934876981480532902386916279812131835125339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 354573304738250990819349586975396296106580477383255962426367025067819 + (237506645876623259574180826774371610463483779244850374868011637425 : Int) * 5) * (1772866523691254954096747934876981480532902386916279812131835125339095 : Int) = (355760837967634107117220491109268154158897896279480214300707083254944 : Int) * 5 * 354573304738250990819349586975396296106580477383255962426367025067819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH3)) = N3.frac (355760837967634107117220491109268154158897896279480214300707083254944) (1772866523691254954096747934876981480532902386916279812131835125339095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1772866523691254954096747934876981480532902386916279812131835125339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1772866523691254954096747934876981480532902386916279812131835125339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355760837967634107117220491109268154158897896279480214300707083254944 : Int) * 1772866523691254954096747934876981480532902386916279812131835125339095 = (355760837967634107117220491109268154158897896279480214300707083254944 : Int) * 1772866523691254954096747934876981480532902386916279812131835125339095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH3)) = q11EdgeS004G009082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 2 3 q11EdgeS004G009082F01LogH3 q11EdgeS004G009082F01LogH2 q11EdgeS004G009082F01LogH3_exact hBridge32
theorem q11EdgeS004G009082F01LogH1_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 1 5 = q11EdgeS004G009082F01LogH1 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH1 = N3.frac (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153) (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F01LogH2 = N3.frac (355760837967634107117220491109268154158897896279480214300707083254944) (1772866523691254954096747934876981480532902386916279812131835125339095) := rfl
  have hInt19 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1772866523691254954096747934876981480532902386916279812131835125339095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309270505388475444025 : Int) * (355760837967634107117220491109268154158897896279480214300707083254944 : Int) * (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) = (22005266831135544691909922764561603044928342721092495535219474648400582733129402535301920 : Int) * 66199079887105704094521 * 1772866523691254954096747934876981480532902386916279812131835125339095 := rfl
  have hBridge23 : ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH2) = N3.frac (22005266831135544691909922764561603044928342721092495535219474648400582733129402535301920) (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 + (22005266831135544691909922764561603044928342721092495535219474648400582733129402535301920 : Int) * 3) * (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) = (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153 : Int) * 3 * 23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH2)) = N3.frac (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153) (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153 : Int) * 23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 = (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153 : Int) * 23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH2)) = q11EdgeS004G009082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 1 4 q11EdgeS004G009082F01LogH2 q11EdgeS004G009082F01LogH1 q11EdgeS004G009082F01LogH2_exact hBridge32
theorem q11EdgeS004G009082F01LogH0_exact : hsum (q11EdgeS004G009082F01LogY ^ 2) 0 6 = q11EdgeS004G009082F01LogH0 := by
  have hBridge1 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt2 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge6 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge8 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F01LogH0 = N3.frac (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004) (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F01LogH1 = N3.frac (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153) (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699) := rfl
  have hInt19 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309270505388475444025 : Int) * (7846147442231986483367144027252063116851867572479039648836404154195778948858749174539075153 : Int) * (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) = (2426581984811580398370819719899828875523523014250071409479951172739528602767474324816683267386431709774519810825 : Int) * 66199079887105704094521 * 23472426526202552816025702313462504541420817689273841459903554038642135098376859316011319699 := rfl
  have hBridge23 : ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH1) = N3.frac (2426581984811580398370819719899828875523523014250071409479951172739528602767474324816683267386431709774519810825) (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 + (2426581984811580398370819719899828875523523014250071409479951172739528602767474324816683267386431709774519810825 : Int) * 1) * (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) = (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004 : Int) * 1 * 1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH1)) = N3.frac (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004) (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004 : Int) * 1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 = (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004 : Int) * 1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F01LogY ^ 2) * q11EdgeS004G009082F01LogH1)) = q11EdgeS004G009082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 0 5 q11EdgeS004G009082F01LogH1 q11EdgeS004G009082F01LogH0 q11EdgeS004G009082F01LogH1_exact hBridge32
theorem q11EdgeS004G009082F01LogP0_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F01LogP0 := by
  have hBridge1 : q11EdgeS004G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082F01LogP1_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F01LogP1 := by
  have hBridge1 : q11EdgeS004G009082F01LogP1 = N3.frac (309270505388475444025) (66199079887105704094521) := rfl
  have hBridge2 : q11EdgeS004G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt4 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge8 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge10 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (309270505388475444025 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 1 * 66199079887105704094521 := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogP0 * (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309270505388475444025 : Int) * 66199079887105704094521 = (309270505388475444025 : Int) * 66199079887105704094521 := rfl
  have hBridge19 : (q11EdgeS004G009082F01LogP0 * (q11EdgeS004G009082F01LogY ^ 2)) = q11EdgeS004G009082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 0 q11EdgeS004G009082F01LogP0 q11EdgeS004G009082F01LogP1 q11EdgeS004G009082F01LogP0_exact hBridge19
theorem q11EdgeS004G009082F01LogP2_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F01LogP2 := by
  have hBridge1 : q11EdgeS004G009082F01LogP2 = N3.frac (95648245503243018658335135860420908200625) (4382318177899402960364168529353852504502219441) := rfl
  have hBridge2 : q11EdgeS004G009082F01LogP1 = N3.frac (309270505388475444025) (66199079887105704094521) := rfl
  have hBridge3 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt4 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge8 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge10 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge9.trans hBridge8
  have hInt11 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4382318177899402960364168529353852504502219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309270505388475444025 : Int) * (309270505388475444025 : Int) * (4382318177899402960364168529353852504502219441 : Int) = (95648245503243018658335135860420908200625 : Int) * 66199079887105704094521 * 66199079887105704094521 := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogP1 * (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (95648245503243018658335135860420908200625) (4382318177899402960364168529353852504502219441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4382318177899402960364168529353852504502219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4382318177899402960364168529353852504502219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95648245503243018658335135860420908200625 : Int) * 4382318177899402960364168529353852504502219441 = (95648245503243018658335135860420908200625 : Int) * 4382318177899402960364168529353852504502219441 := rfl
  have hBridge19 : (q11EdgeS004G009082F01LogP1 * (q11EdgeS004G009082F01LogY ^ 2)) = q11EdgeS004G009082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 1 q11EdgeS004G009082F01LogP1 q11EdgeS004G009082F01LogP2 q11EdgeS004G009082F01LogP1_exact hBridge19
theorem q11EdgeS004G009082F01LogP3_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F01LogP3 := by
  have hBridge1 : q11EdgeS004G009082F01LogP3 = N3.frac (29581181226308942160272271177574085462401647802256560657515625) (290105431149478083397649662070778787723565845131754878348845747782761) := rfl
  have hBridge2 : q11EdgeS004G009082F01LogP2 = N3.frac (95648245503243018658335135860420908200625) (4382318177899402960364168529353852504502219441) := rfl
  have hBridge3 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt4 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge8 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge10 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge9.trans hBridge8
  have hInt11 : (4382318177899402960364168529353852504502219441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (290105431149478083397649662070778787723565845131754878348845747782761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95648245503243018658335135860420908200625 : Int) * (309270505388475444025 : Int) * (290105431149478083397649662070778787723565845131754878348845747782761 : Int) = (29581181226308942160272271177574085462401647802256560657515625 : Int) * 4382318177899402960364168529353852504502219441 * 66199079887105704094521 := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogP2 * (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (29581181226308942160272271177574085462401647802256560657515625) (290105431149478083397649662070778787723565845131754878348845747782761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (290105431149478083397649662070778787723565845131754878348845747782761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (290105431149478083397649662070778787723565845131754878348845747782761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29581181226308942160272271177574085462401647802256560657515625 : Int) * 290105431149478083397649662070778787723565845131754878348845747782761 = (29581181226308942160272271177574085462401647802256560657515625 : Int) * 290105431149478083397649662070778787723565845131754878348845747782761 := rfl
  have hBridge19 : (q11EdgeS004G009082F01LogP2 * (q11EdgeS004G009082F01LogY ^ 2)) = q11EdgeS004G009082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 2 q11EdgeS004G009082F01LogP2 q11EdgeS004G009082F01LogP3 q11EdgeS004G009082F01LogP2_exact hBridge19
theorem q11EdgeS004G009082F01LogP4_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F01LogP4 := by
  have hBridge1 : q11EdgeS004G009082F01LogP4 = N3.frac (9148586867848648339597556562125095346473418600975804226986272187538353375250390625) (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481) := rfl
  have hBridge2 : q11EdgeS004G009082F01LogP3 = N3.frac (29581181226308942160272271177574085462401647802256560657515625) (290105431149478083397649662070778787723565845131754878348845747782761) := rfl
  have hBridge3 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt4 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge8 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge10 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge9.trans hBridge8
  have hInt11 : (290105431149478083397649662070778787723565845131754878348845747782761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29581181226308942160272271177574085462401647802256560657515625 : Int) * (309270505388475444025 : Int) * (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 : Int) = (9148586867848648339597556562125095346473418600975804226986272187538353375250390625 : Int) * 290105431149478083397649662070778787723565845131754878348845747782761 * 66199079887105704094521 := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogP3 * (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (9148586867848648339597556562125095346473418600975804226986272187538353375250390625) (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9148586867848648339597556562125095346473418600975804226986272187538353375250390625 : Int) * 19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 = (9148586867848648339597556562125095346473418600975804226986272187538353375250390625 : Int) * 19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 := rfl
  have hBridge19 : (q11EdgeS004G009082F01LogP3 * (q11EdgeS004G009082F01LogY ^ 2)) = q11EdgeS004G009082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 3 q11EdgeS004G009082F01LogP3 q11EdgeS004G009082F01LogP4 q11EdgeS004G009082F01LogP3_exact hBridge19
theorem q11EdgeS004G009082F01LogP5_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F01LogP5 := by
  have hBridge1 : q11EdgeS004G009082F01LogP5 = N3.frac (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625) (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601) := rfl
  have hBridge2 : q11EdgeS004G009082F01LogP4 = N3.frac (9148586867848648339597556562125095346473418600975804226986272187538353375250390625) (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481) := rfl
  have hBridge3 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt4 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge8 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge10 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge9.trans hBridge8
  have hInt11 : (19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9148586867848648339597556562125095346473418600975804226986272187538353375250390625 : Int) * (309270505388475444025 : Int) * (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 : Int) = (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625 : Int) * 19204712612347543213111938256469321897526123563951324830830180577070837807762884894918352481 * 66199079887105704094521 := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogP4 * (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625) (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625 : Int) * 1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 = (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625 : Int) * 1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 := rfl
  have hBridge19 : (q11EdgeS004G009082F01LogP4 * (q11EdgeS004G009082F01LogY ^ 2)) = q11EdgeS004G009082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 4 q11EdgeS004G009082F01LogP4 q11EdgeS004G009082F01LogP5 q11EdgeS004G009082F01LogP4_exact hBridge19
theorem q11EdgeS004G009082F01LogP6_exact : (q11EdgeS004G009082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F01LogP6 := by
  have hBridge1 : q11EdgeS004G009082F01LogP6 = N3.frac (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625) (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121) := rfl
  have hBridge2 : q11EdgeS004G009082F01LogP5 = N3.frac (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625) (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601) := rfl
  have hBridge3 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hInt4 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge8 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge10 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge9.trans hBridge8
  have hInt11 : (1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2829388084209921081243535474955731886253583052116902974934948872867405230865612709208768568601572265625 : Int) * (309270505388475444025 : Int) * (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 : Int) = (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625 : Int) * 1271334304433701492530206092052925051227065630621039782296884520780309400236733360077230044644631742330229218856601 * 66199079887105704094521 := rfl
  have hBridge15 : (q11EdgeS004G009082F01LogP5 * (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625) (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625 : Int) * 84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 = (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625 : Int) * 84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 := rfl
  have hBridge19 : (q11EdgeS004G009082F01LogP5 * (q11EdgeS004G009082F01LogY ^ 2)) = q11EdgeS004G009082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01LogY ^ 2) 5 q11EdgeS004G009082F01LogP5 q11EdgeS004G009082F01LogP6 q11EdgeS004G009082F01LogP5_exact hBridge19
def q11EdgeS004G009082F01LogPositive : QI := ⟨((181122120569 : Rat) / 68719476736), ((2897953929107 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082F01LogPositive_exact : logPos q11EdgeS004G009082F01LogArgument q11EdgeS004G009082F01LogK = q11EdgeS004G009082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082F01LogArgument q11EdgeS004G009082F01LogK q11EdgeS004G009082F01LogDown q11EdgeS004G009082F01LogUp q11EdgeS004G009082F01LogY q11EdgeS004G009082F01LogH0 q11EdgeS004G009082F01LogP6 q11EdgeS004G009082F01LogPositive
    q11EdgeS004G009082F01LogDown_exact q11EdgeS004G009082F01LogUp_exact q11EdgeS004G009082F01LogY_exact q11EdgeS004G009082F01LogH0_exact q11EdgeS004G009082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F01LogDown = N3.frac (119852865067) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G009082F01LogUp = N3.frac (958822920537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082F01LogY = N3.frac (-17586088405) (257291818539) := rfl
  have hBridge7 : q11EdgeS004G009082F01LogH0 = N3.frac (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004) (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179) := rfl
  have hBridge8 : q11EdgeS004G009082F01LogP6 = N3.frac (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625) (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (119852865067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119852865066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (257291818539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257291818538 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17586088405 : Int) * 1 < (0 : Int) * 257291818539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17586088404 rfl
  have hBridge16 : q11EdgeS004G009082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082F01LogY) = N3.frac (17586088405) (257291818539) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17586088405) (257291818539))
  have hInt18 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17586088405 : Int) * (1556279620737113404601956043340141558153048182662187583105672143237562128892108247752542293388603005668943565080004 : Int) * (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) = (-27368870993182747597840532814103740926893953860521819087189634767921590515376620351805851335033419477142757698452821241753620 : Int) * 257291818539 * 1553853038752301824203585223620241729277524659647937511696192192064822600289340773427725610121216573959169045269179 := rfl
  have hBridge22 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0) = N3.frac (-27368870993182747597840532814103740926893953860521819087189634767921590515376620351805851335033419477142757698452821241753620) (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27368870993182747597840532814103740926893953860521819087189634767921590515376620351805851335033419477142757698452821241753620 : Int) * (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) = (-54737741986365495195681065628207481853787907721043638174379269535843181030753240703611702670066838954285515396905642483507240 : Int) * 1 * 399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) = N3.frac (-54737741986365495195681065628207481853787907721043638174379269535843181030753240703611702670066838954285515396905642483507240) (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21653978210979912790733093092977176785862824705219280596331964849711971846278950115929196273878401853259467175971935561519869303324850753272498080219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17586088405 : Int) * (875046282743732611138827427671264595900515400318847372012462579456580922667288151721540537953094974494797349826797119140625 : Int) * (21653978210979912790733093092977176785862824705219280596331964849711971846278950115929196273878401853259467175971935561519869303324850753272498080219 : Int) = (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * 257291818539 * 84161161182424568640601896620329972978406057474623680483729183603428624706716952029188736697976430688713820797656247862429701147648783121 := rfl
  have hBridge32 : ((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) = N3.frac (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125) (21653978210979912790733093092977176785862824705219280596331964849711971846278950115929196273878401853259467175971935561519869303324850753272498080219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (257291818539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17586088405 : Int) * (-17586088405 : Int) * (66199079887105704094521 : Int) = (309270505388475444025 : Int) * 257291818539 * 257291818539 := rfl
  have hBridge37 : (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) = N3.frac (309270505388475444025) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082F01LogY ^ 2) = (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogY) := pow_two q11EdgeS004G009082F01LogY
  have hBridge39 : (q11EdgeS004G009082F01LogY ^ 2) = N3.frac (309270505388475444025) (66199079887105704094521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 66199079887105704094521 - (309270505388475444025 : Int) * 1) * (66199079887105704094521 : Int) = (65889809381717228650496 : Int) * 1 * 66199079887105704094521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2)) = N3.frac (65889809381717228650496) (66199079887105704094521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21653978210979912790733093092977176785862824705219280596331964849711971846278950115929196273878401853259467175971935561519869303324850753272498080219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (66199079887105704094521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21552814617824213563573968246800817363685435061093770872277249934228436445098532742900956547202726104533240682341588915142697090365830691459898015744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (65889809381717228650496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * 66199079887105704094521 * (21552814617824213563573968246800817363685435061093770872277249934228436445098532742900956547202726104533240682341588915142697090365830691459898015744 : Int) = (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * 21653978210979912790733093092977176785862824705219280596331964849711971846278950115929196273878401853259467175971935561519869303324850753272498080219 * (65889809381717228650496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))) = N3.frac (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125) (21552814617824213563573968246800817363685435061093770872277249934228436445098532742900956547202726104533240682341588915142697090365830691459898015744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21552814617824213563573968246800817363685435061093770872277249934228436445098532742900956547202726104533240682341588915142697090365830691459898015744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * (10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 : Int) = (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * 1 * 21552814617824213563573968246800817363685435061093770872277249934228436445098532742900956547202726104533240682341588915142697090365830691459898015744 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2)))) = N3.frac (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125) (10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G009082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G009082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((958822920537 : Int) * 137438953472 - (119852865067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G009082F01LogUp - q11EdgeS004G009082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (958822920536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (119852865067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (958822920536 : Int) = (1 : Int) * 1099511627776 * (119852865067 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082F01LogUp - q11EdgeS004G009082F01LogDown) / q11EdgeS004G009082F01LogDown) = N3.frac (1) (958822920536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-54737741986365495195681065628207481853787907721043638174379269535843181030753240703611702670066838954285515396905642483507240 : Int) * 10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 - (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * 399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481) * (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) = (-16229967234602759428202446197674766799930662690134475863807751651510477684251572155743819408617238369821818274495015564355807498098832096407751644055 : Int) * 399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 * 10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) = N3.frac (-16229967234602759428202446197674766799930662690134475863807751651510477684251572155743819408617238369821818274495015564355807498098832096407751644055) (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16229967234602759428202446197674766799930662690134475863807751651510477684251572155743819408617238369821818274495015564355807498098832096407751644055 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592) * (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 : Int) = (148980155871329247738009748810299592308273108731419187281395845384389021924058386642762351792515518420744350995024467321555270423404326871937364517659917272303984253 : Int) * 118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogK : Rat) * L2.lo)) = N3.frac (148980155871329247738009748810299592308273108731419187281395845384389021924058386642762351792515518420744350995024467321555270423404326871937364517659917272303984253) (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-54737741986365495195681065628207481853787907721043638174379269535843181030753240703611702670066838954285515396905642483507240 : Int) * 10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 + (15388641286797907659168906871065602461653064415071215071913089684077768965063397837784064843234385964826726406613765575206348876953125 : Int) * 399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481) * (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) = (-16229967234602420878094136643706265083979499246880319496390620084778895596278522444826588013864807120395267118003789376374861995256177556732458675305 : Int) * 399793674082930975921547527548920971656588438301234873884947871578010972198871195172700290710791116541021794790623479677509481 * 10776407308912106781786984123400408681842717530546885436138624967114218222549266371450478273601363052266620341170794457571348545182915345729949007872 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) = N3.frac (-16229967234602420878094136643706265083979499246880319496390620084778895596278522444826588013864807120395267118003789376374861995256177556732458675305) (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (958822920536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16229967234602420878094136643706265083979499246880319496390620084778895596278522444826588013864807120395267118003789376374861995256177556732458675305 : Int) * 958822920536 + (1 : Int) * 118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592) * (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) = (-16229967234478789623710097907700859557317175474718860995839262819036857034871872162067309190485218101311164206335956422299337522344324639703463472233 : Int) * 118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 * 958822920536 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogUp - q11EdgeS004G009082F01LogDown) / q11EdgeS004G009082F01LogDown)) = N3.frac (-16229967234478789623710097907700859557317175474718860995839262819036857034871872162067309190485218101311164206335956422299337522344324639703463472233) (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16229967234478789623710097907700859557317175474718860995839262819036857034871872162067309190485218101311164206335956422299337522344324639703463472233 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592) * (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 : Int) = (148980155871388361147512975191394543909784164924220297000657762691202111108137461260257667258406492460229555268342528728814353823542238865363414469122685958222848387 : Int) * 118540480398033174599656825357404495500269892836015739797524874638256400448041930085955261009614993574932823752878739033284833997012068803029439086592 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogUp - q11EdgeS004G009082F01LogDown) / q11EdgeS004G009082F01LogDown)) + ((q11EdgeS004G009082F01LogK : Rat) * L2.hi)) = N3.frac (148980155871388361147512975191394543909784164924220297000657762691202111108137461260257667258406492460229555268342528728814353823542238865363414469122685958222848387) (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2897953929104 : Int) * 56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 ≤ (148980155871329247738009748810299592308273108731419187281395845384389021924058386642762351792515518420744350995024467321555270423404326871937364517659917272303984253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54872296726820018709301539870221509368247906869166692694559987225375963433033351723099361922605339653272815125584962050350111659454776251006754460451567906301411328 rfl
  have hInt115 : (148980155871329247738009748810299592308273108731419187281395845384389021924058386642762351792515518420744350995024467321555270423404326871937364517659917272303984253 : Int) * 1099511627776 < ((2897953929104 : Int)+1) * 56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1652209078211364137367097099060877173247365212215934696074966577808736792816720224930757501077346949764458163560860013708589854318221034373341539548432093698588671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogK : Rat) * L2.lo))) = N3.frac (2897953929104) 1099511627776 := root129_rdn_cert (2897953929104 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2897953929107 : Int)-1) * 56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 < (148980155871388361147512975191394543909784164924220297000657762691202111108137461260257667258406492460229555268342528728814353823542238865363414469122685958222848387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6819166223038958817500214525016232093010803151246517214055783388849599163372083783451795375775014071011171023453369769609067413617974894961152574862362145625997311 rfl
  have hInt119 : (148980155871388361147512975191394543909784164924220297000657762691202111108137461260257667258406492460229555268342528728814353823542238865363414469122685958222848387 : Int) * 1099511627776 ≤ (2897953929107 : Int) * 56524505805031382846668636969282386541495272081382627390634953803184700225850071948030119423682686603037273289145822064058701513772997285380096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49705339581992424029168422444266154448484468930136110176579170414335101062477988164578324047907672532026102265692452294449634100155022390418943425137637854374002688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogUp - q11EdgeS004G009082F01LogDown) / q11EdgeS004G009082F01LogDown)) + ((q11EdgeS004G009082F01LogK : Rat) * L2.hi))) = N3.frac (2897953929107) 1099511627776 := root129_rup_cert (2897953929107 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082F01LogPositive.lo = N3.frac (181122120569) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G009082F01LogPositive.hi = N3.frac (2897953929107) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2897953929104 : Int) * 68719476736 = (181122120569 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogK : Rat) * L2.lo))) = q11EdgeS004G009082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2897953929107 : Int) * 1099511627776 = (2897953929107 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082F01LogY * q11EdgeS004G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F01LogY) * q11EdgeS004G009082F01LogP6) / ((1 : Rat) - (q11EdgeS004G009082F01LogY ^ 2))))) + ((q11EdgeS004G009082F01LogUp - q11EdgeS004G009082F01LogDown) / q11EdgeS004G009082F01LogDown)) + ((q11EdgeS004G009082F01LogK : Rat) * L2.hi))) = q11EdgeS004G009082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082F01LogValue : QI := ⟨((181122120569 : Rat) / 68719476736), ((2897953929107 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082F01LogValue_exact : logI q11EdgeS004G009082F01LogArgument = q11EdgeS004G009082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082F01LogArgument q11EdgeS004G009082F01LogK q11EdgeS004G009082F01LogPositive q11EdgeS004G009082F01LogValue q11EdgeS004G009082F01LogK_exact q11EdgeS004G009082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F01LogArgument = N3.frac (102714043689391131722461142119807207343561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (102714043689391131722461142119807207343561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102714043689391131722461142119807207343560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F01LogPositive.lo = N3.frac (181122120569) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G009082F01LogPositive.hi = N3.frac (2897953929107) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082F01LogValue.lo = N3.frac (181122120569) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G009082F01LogValue.hi = N3.frac (2897953929107) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (181122120569 : Int) * 68719476736 = (181122120569 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G009082F01LogPositive.lo = q11EdgeS004G009082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2897953929107 : Int) * 1099511627776 = (2897953929107 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082F01LogPositive.hi = q11EdgeS004G009082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082F01AtanMagnitude : Rat := ((315546773398447192669 : Rat) / 56073857431250000000)
def q11EdgeS004G009082F01AtanReduced : Rat := ((56073857431250000000 : Rat) / 315546773398447192669)
def q11EdgeS004G009082F01AtanRatio : Rat := ((-5367726098438070157 : Rat) / 77544761825002280628)
def q11EdgeS004G009082F01AtanDown : Rat := ((-38054648187 : Rat) / 549755813888)
def q11EdgeS004G009082F01AtanUp : Rat := ((-76109296373 : Rat) / 1099511627776)
def q11EdgeS004G009082F01AtanIndex : Nat := 1
theorem q11EdgeS004G009082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082F01AtanArgument = q11EdgeS004G009082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082F01AtanArgument = N3.frac (315546773398447192669) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (315546773398447192669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315546773398447192669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082F01AtanMagnitude = N3.frac (315546773398447192669) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315546773398447192669 : Int) * 56073857431250000000 = (315546773398447192669 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082F01AtanArgument = q11EdgeS004G009082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082F01AtanMagnitude = q11EdgeS004G009082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G009082F01AtanMagnitude = N3.frac (315546773398447192669) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (315546773398447192669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259472915967197192668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (315546773398447192669 : Int) = (56073857431250000000 : Int) * 1 * (315546773398447192669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082F01AtanMagnitude) = N3.frac (56073857431250000000) (315546773398447192669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082F01AtanReduced = N3.frac (56073857431250000000) (315546773398447192669) := rfl
  have hInt14 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 315546773398447192669 = (56073857431250000000 : Int) * 315546773398447192669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082F01AtanMagnitude) = q11EdgeS004G009082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082F01AtanIndex_exact : atIdx q11EdgeS004G009082F01AtanReduced = q11EdgeS004G009082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G009082F01AtanReduced = N3.frac (56073857431250000000) (315546773398447192669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (315546773398447192669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315546773398447192668 rfl
  have hInt12 : (1 : Int) * 315546773398447192669 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133044086051552807331 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (315546773398447192669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315546773398447192668 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (56073857431250000000 : Int) * 8 < (3 : Int) * 315546773398447192669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498049460745341578006 rfl
  have hBridge25 : q11EdgeS004G009082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082F01AtanIndex]
theorem q11EdgeS004G009082F01AtanRatio_exact : (q11EdgeS004G009082F01AtanReduced - (q11EdgeS004G009082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082F01AtanReduced * ((q11EdgeS004G009082F01AtanIndex : Rat) / 4)) = q11EdgeS004G009082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G009082F01AtanReduced = N3.frac (56073857431250000000) (315546773398447192669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1262187093593788770676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 4 - (1 : Int) * 315546773398447192669) * (1262187093593788770676 : Int) = (-91251343673447192669 : Int) * 315546773398447192669 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082F01AtanReduced - ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-91251343673447192669) (1262187093593788770676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (315546773398447192669 : Int) = (14018464357812500000 : Int) * 315546773398447192669 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082F01AtanReduced * ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14018464357812500000) (315546773398447192669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 315546773398447192669 + (14018464357812500000 : Int) * 1) * (315546773398447192669 : Int) = (329565237756259692669 : Int) * 1 * 315546773398447192669 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082F01AtanReduced * ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (329565237756259692669) (315546773398447192669) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1262187093593788770676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (315546773398447192669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77544761825002280628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329565237756259692669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-91251343673447192669 : Int) * 315546773398447192669 * (77544761825002280628 : Int) = (-5367726098438070157 : Int) * 1262187093593788770676 * (329565237756259692669 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F01AtanReduced - ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F01AtanReduced * ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5367726098438070157) (77544761825002280628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082F01AtanRatio = N3.frac (-5367726098438070157) (77544761825002280628) := rfl
  have hInt35 : (77544761825002280628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (77544761825002280628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5367726098438070157 : Int) * 77544761825002280628 = (-5367726098438070157 : Int) * 77544761825002280628 := rfl
  have hBridge38 : ((q11EdgeS004G009082F01AtanReduced - ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F01AtanReduced * ((q11EdgeS004G009082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082F01AtanDown_exact : rdn q11EdgeS004G009082F01AtanRatio = q11EdgeS004G009082F01AtanDown := by
  have hBridge1 : q11EdgeS004G009082F01AtanRatio = N3.frac (-5367726098438070157) (77544761825002280628) := rfl
  have hInt2 : 0 < (77544761825002280628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76109296374 : Int) * 77544761825002280628 ≤ (-5367726098438070157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40979570091212962040 rfl
  have hInt4 : (-5367726098438070157 : Int) * 1099511627776 < ((-76109296374 : Int)+1) * 77544761825002280628 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36565191733789318587 rfl
  have hBridge5 : (rdn q11EdgeS004G009082F01AtanRatio) = N3.frac (-76109296374) 1099511627776 := root129_rdn_cert (-76109296374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76109296374 : Int) * 549755813888 = (-38054648187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082F01AtanRatio) = q11EdgeS004G009082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082F01AtanUp_exact : rup q11EdgeS004G009082F01AtanRatio = q11EdgeS004G009082F01AtanUp := by
  have hBridge1 : q11EdgeS004G009082F01AtanRatio = N3.frac (-5367726098438070157) (77544761825002280628) := rfl
  have hInt2 : 0 < (77544761825002280628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76109296373 : Int)-1) * 77544761825002280628 < (-5367726098438070157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40979570091212962039 rfl
  have hInt4 : (-5367726098438070157 : Int) * 1099511627776 ≤ (-76109296373 : Int) * 77544761825002280628 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36565191733789318588 rfl
  have hBridge5 : (rup q11EdgeS004G009082F01AtanRatio) = N3.frac (-76109296373) 1099511627776 := root129_rup_cert (-76109296373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F01AtanUp = N3.frac (-76109296373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76109296373 : Int) * 1099511627776 = (-76109296373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082F01AtanRatio) = q11EdgeS004G009082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082F01AtanH0 : Rat := ((969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G009082F01AtanH1 : Rat := ((3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G009082F01AtanH2 : Rat := ((2118489472833220153879333371906147701858767373918402598569896575847927493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G009082F01AtanH3 : Rat := ((1001052474151039542545129467755715531269126811415 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G009082F01AtanH4 : Rat := ((3311512597702503148959263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G009082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F01AtanP1 : Rat := ((1448156248636342386969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G009082F01AtanP2 : Rat := ((2097156520464483911517713898077404541006961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G009082F01AtanP3 : Rat := ((3037010319479091824639828733021108427111403969190937405584691209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G009082F01AtanP4 : Rat := ((4398065471326701327164698897754084269284835417206087464310162711856454307019850455521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G009082F01AtanP5 : Rat := ((6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G009082F01AtanP6 : Rat := ((9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G009082F01AtanH6_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 6 0 = q11EdgeS004G009082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082F01AtanH5_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 5 1 = q11EdgeS004G009082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1448156248636342386969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH6)) = q11EdgeS004G009082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F01AtanDown ^ 2) 5 0 q11EdgeS004G009082F01AtanH6 q11EdgeS004G009082F01AtanH5 q11EdgeS004G009082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e5da973d82b42bf : q11EdgeS004G009082F01AtanH4 = N3.frac (3311512597702503148959263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanH4_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 4 2 = q11EdgeS004G009082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH4 = N3.frac (3311512597702503148959263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1e5da973d82b42bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1448156248636342386969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1448156248636342386969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH5) = N3.frac (-1448156248636342386969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1448156248636342386969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311512597702503148959263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH5)) = N3.frac (3311512597702503148959263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311512597702503148959263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311512597702503148959263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH5)) = q11EdgeS004G009082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F01AtanDown ^ 2) 4 1 q11EdgeS004G009082F01AtanH5 q11EdgeS004G009082F01AtanH4 q11EdgeS004G009082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_701b60c2a8530c2a : q11EdgeS004G009082F01AtanH3 = N3.frac (1001052474151039542545129467755715531269126811415) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanH3_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 3 3 = q11EdgeS004G009082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH3 = N3.frac (1001052474151039542545129467755715531269126811415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_701b60c2a8530c2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F01AtanH4 = N3.frac (3311512597702503148959263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1e5da973d82b42bf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1448156248636342386969 : Int) * (3311512597702503148959263 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-532843073422316245700550676675577820618115983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH4) = N3.frac (-532843073422316245700550676675577820618115983) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-532843073422316245700550676675577820618115983 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001052474151039542545129467755715531269126811415 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH4)) = N3.frac (1001052474151039542545129467755715531269126811415) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001052474151039542545129467755715531269126811415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001052474151039542545129467755715531269126811415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH4)) = q11EdgeS004G009082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F01AtanDown ^ 2) 3 2 q11EdgeS004G009082F01AtanH4 q11EdgeS004G009082F01AtanH3 q11EdgeS004G009082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_22b05e4508f290c4 : q11EdgeS004G009082F01AtanH2 = N3.frac (2118489472833220153879333371906147701858767373918402598569896575847927493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanH2_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 2 4 = q11EdgeS004G009082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH2 = N3.frac (2118489472833220153879333371906147701858767373918402598569896575847927493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22b05e4508f290c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F01AtanH3 = N3.frac (1001052474151039542545129467755715531269126811415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_701b60c2a8530c2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1448156248636342386969 : Int) * (1001052474151039542545129467755715531269126811415 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1449680395654698530114286735035227499234837902015292084032177016451135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH3) = N3.frac (-1449680395654698530114286735035227499234837902015292084032177016451135) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1449680395654698530114286735035227499234837902015292084032177016451135 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118489472833220153879333371906147701858767373918402598569896575847927493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH3)) = N3.frac (2118489472833220153879333371906147701858767373918402598569896575847927493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118489472833220153879333371906147701858767373918402598569896575847927493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118489472833220153879333371906147701858767373918402598569896575847927493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH3)) = q11EdgeS004G009082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F01AtanDown ^ 2) 2 3 q11EdgeS004G009082F01AtanH3 q11EdgeS004G009082F01AtanH2 q11EdgeS004G009082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d051288516b43a55 : q11EdgeS004G009082F01AtanH1 = N3.frac (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanH1_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 1 5 = q11EdgeS004G009082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH1 = N3.frac (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d051288516b43a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F01AtanH2 = N3.frac (2118489472833220153879333371906147701858767373918402598569896575847927493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_22b05e4508f290c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1448156248636342386969 : Int) * (2118489472833220153879333371906147701858767373918402598569896575847927493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3067903767753738675711267852559047947134872620164768754137767655237482389701456200047260038717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH2) = N3.frac (-3067903767753738675711267852559047947134872620164768754137767655237482389701456200047260038717) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3067903767753738675711267852559047947134872620164768754137767655237482389701456200047260038717 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH2)) = N3.frac (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH2)) = q11EdgeS004G009082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F01AtanDown ^ 2) 1 4 q11EdgeS004G009082F01AtanH2 q11EdgeS004G009082F01AtanH1 q11EdgeS004G009082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_140672449fbae28a : q11EdgeS004G009082F01AtanH0 = N3.frac (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanH0_exact : hsum (-q11EdgeS004G009082F01AtanDown ^ 2) 0 6 = q11EdgeS004G009082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge8 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (-1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F01AtanH0 = N3.frac (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_140672449fbae28a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F01AtanH1 = N3.frac (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d051288516b43a55
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1448156248636342386969 : Int) * (3203120541937169962574754309236375841010318980214940523540754740048172687305687083582828545940809 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1546206342647246692048764073731683112424514076660855240847998732287555834979578780636727849484208973689759291615639307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH1) = N3.frac (-1546206342647246692048764073731683112424514076660855240847998732287555834979578780636727849484208973689759291615639307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1546206342647246692048764073731683112424514076660855240847998732287555834979578780636727849484208973689759291615639307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH1)) = N3.frac (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F01AtanDown ^ 2)) * q11EdgeS004G009082F01AtanH1)) = q11EdgeS004G009082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F01AtanDown ^ 2) 0 5 q11EdgeS004G009082F01AtanH1 q11EdgeS004G009082F01AtanH0 q11EdgeS004G009082F01AtanH1_exact hBridge33
theorem q11EdgeS004G009082F01AtanP0_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69dfeb42a3ce9be0 : q11EdgeS004G009082F01AtanP1 = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanP1_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP1 = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_69dfeb42a3ce9be0
  have hBridge2 : q11EdgeS004G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge10 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1448156248636342386969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01AtanP0 * (q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448156248636342386969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1448156248636342386969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F01AtanP0 * (q11EdgeS004G009082F01AtanDown ^ 2)) = q11EdgeS004G009082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01AtanDown ^ 2) 0 q11EdgeS004G009082F01AtanP0 q11EdgeS004G009082F01AtanP1 q11EdgeS004G009082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b36d54b98433045 : q11EdgeS004G009082F01AtanP2 = N3.frac (2097156520464483911517713898077404541006961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanP2_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP2 = N3.frac (2097156520464483911517713898077404541006961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b36d54b98433045
  have hBridge2 : q11EdgeS004G009082F01AtanP1 = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_69dfeb42a3ce9be0
  have hBridge3 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge10 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448156248636342386969 : Int) * (1448156248636342386969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2097156520464483911517713898077404541006961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01AtanP1 * (q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (2097156520464483911517713898077404541006961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2097156520464483911517713898077404541006961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2097156520464483911517713898077404541006961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F01AtanP1 * (q11EdgeS004G009082F01AtanDown ^ 2)) = q11EdgeS004G009082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01AtanDown ^ 2) 1 q11EdgeS004G009082F01AtanP1 q11EdgeS004G009082F01AtanP2 q11EdgeS004G009082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a401763b1b26f01 : q11EdgeS004G009082F01AtanP3 = N3.frac (3037010319479091824639828733021108427111403969190937405584691209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanP3_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP3 = N3.frac (3037010319479091824639828733021108427111403969190937405584691209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6a401763b1b26f01
  have hBridge2 : q11EdgeS004G009082F01AtanP2 = N3.frac (2097156520464483911517713898077404541006961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b36d54b98433045
  have hBridge3 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge10 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2097156520464483911517713898077404541006961 : Int) * (1448156248636342386969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3037010319479091824639828733021108427111403969190937405584691209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01AtanP2 * (q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (3037010319479091824639828733021108427111403969190937405584691209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3037010319479091824639828733021108427111403969190937405584691209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3037010319479091824639828733021108427111403969190937405584691209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F01AtanP2 * (q11EdgeS004G009082F01AtanDown ^ 2)) = q11EdgeS004G009082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01AtanDown ^ 2) 2 q11EdgeS004G009082F01AtanP2 q11EdgeS004G009082F01AtanP3 q11EdgeS004G009082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df75c67c0b0bea11 : q11EdgeS004G009082F01AtanP4 = N3.frac (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanP4_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP4 = N3.frac (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_df75c67c0b0bea11
  have hBridge2 : q11EdgeS004G009082F01AtanP3 = N3.frac (3037010319479091824639828733021108427111403969190937405584691209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6a401763b1b26f01
  have hBridge3 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge10 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3037010319479091824639828733021108427111403969190937405584691209 : Int) * (1448156248636342386969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01AtanP3 * (q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F01AtanP3 * (q11EdgeS004G009082F01AtanDown ^ 2)) = q11EdgeS004G009082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01AtanDown ^ 2) 3 q11EdgeS004G009082F01AtanP3 q11EdgeS004G009082F01AtanP4 q11EdgeS004G009082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c035550ebf06aeb5 : q11EdgeS004G009082F01AtanP5 = N3.frac (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanP5_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP5 = N3.frac (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c035550ebf06aeb5
  have hBridge2 : q11EdgeS004G009082F01AtanP4 = N3.frac (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_df75c67c0b0bea11
  have hBridge3 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge10 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4398065471326701327164698897754084269284835417206087464310162711856454307019850455521 : Int) * (1448156248636342386969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01AtanP4 * (q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F01AtanP4 * (q11EdgeS004G009082F01AtanDown ^ 2)) = q11EdgeS004G009082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01AtanDown ^ 2) 4 q11EdgeS004G009082F01AtanP4 q11EdgeS004G009082F01AtanP5 q11EdgeS004G009082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b35ef007a1fb465 : q11EdgeS004G009082F01AtanP6 = N3.frac (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanP6_exact : (q11EdgeS004G009082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G009082F01AtanP6 = N3.frac (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b35ef007a1fb465
  have hBridge2 : q11EdgeS004G009082F01AtanP5 = N3.frac (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c035550ebf06aeb5
  have hBridge3 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38054648187 : Int) * (-38054648187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1448156248636342386969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F01AtanDown ^ 2) = (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanDown) := pow_two q11EdgeS004G009082F01AtanDown
  have hBridge10 : (q11EdgeS004G009082F01AtanDown ^ 2) = N3.frac (1448156248636342386969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6369085994213502856233423983574214999674346158164168605014471811108065520864820988206274656939655104505849 : Int) * (1448156248636342386969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F01AtanP5 * (q11EdgeS004G009082F01AtanDown ^ 2)) = N3.frac (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F01AtanP5 * (q11EdgeS004G009082F01AtanDown ^ 2)) = q11EdgeS004G009082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F01AtanDown ^ 2) 5 q11EdgeS004G009082F01AtanP5 q11EdgeS004G009082F01AtanP6 q11EdgeS004G009082F01AtanP5_exact hBridge19
def q11EdgeS004G009082F01AtanSeries : QI := ⟨((-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507 : Rat) / (5005 * 2 ^ 507)), ((-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G009082F01AtanShifted : QI := ⟨((35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G009082F01AtanPositive : QI := ⟨((278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909 : Rat) / (477313995361328125 * 2 ^ 507)), ((278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G009082F01AtanValue : QI := ⟨((766870010873 : Rat) / 549755813888), ((383435005437 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_013d649b1dc3bc24 : q11EdgeS004G009082F01AtanSeries.lo = N3.frac (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54d9a13fedce87bb : q11EdgeS004G009082F01AtanSeries.hi = N3.frac (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanSeries_exact : atser q11EdgeS004G009082F01AtanRatio = q11EdgeS004G009082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082F01AtanRatio q11EdgeS004G009082F01AtanDown q11EdgeS004G009082F01AtanUp q11EdgeS004G009082F01AtanH0 q11EdgeS004G009082F01AtanP6 q11EdgeS004G009082F01AtanSeries
    q11EdgeS004G009082F01AtanDown_exact q11EdgeS004G009082F01AtanUp_exact q11EdgeS004G009082F01AtanH0_exact q11EdgeS004G009082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F01AtanDown = N3.frac (-38054648187) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G009082F01AtanUp = N3.frac (-76109296373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082F01AtanH0 = N3.frac (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_140672449fbae28a
  have hBridge7 : q11EdgeS004G009082F01AtanP6 = N3.frac (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9b35ef007a1fb465
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38054648187 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38054648186 rfl
  have hBridge11 : q11EdgeS004G009082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-38054648187 : Int) * (969319226336512721098506783993806961044740261547607750657397950748327028614711690684610792670880112415785554389544306933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-36887102139131016473853727835917126689349204619988577102741696984582338452755935361438828890113540757637729937530862151584059980471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanH0) = N3.frac (-36887102139131016473853727835917126689349204619988577102741696984582338452755935361438828890113540757637729937530862151584059980471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082F01AtanDown) = N3.frac (38054648187) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38054648187) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38054648187 : Int) * (9223431680622495391588925617592325081821150975313413967037713340758300822303035779827619418067288311495429911687409099881881681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) = N3.frac (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) / (13 : Rat)) = N3.frac (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-36887102139131016473853727835917126689349204619988577102741696984582338452755935361438828890113540757637729937530862151584059980471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanH0) - (((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) / (13 : Rat))) = N3.frac (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-36887102139131016473853727835917126689349204619988577102741696984582338452755935361438828890113540757637729937530862151584059980471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (350994447682919207284945363302787628980039889620963890577512195743513585592654829703413248460280328187055853147580832813547350626015162347 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-144929753106961756715243676522633933377606641144272408847401506346054349065905440721037929885168748643690889039930029845348141909227201733095467989762535317 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanH0) + (((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) / (13 : Rat))) = N3.frac (-144929753106961756715243676522633933377606641144272408847401506346054349065905440721037929885168748643690889039930029845348141909227201733095467989762535317) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-76109296373 : Int) * 549755813888 - (-38054648187 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G009082F01AtanUp - q11EdgeS004G009082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-144929753106961756715243676522633933377606641144272408847401506346054349065905440721037929885168748643690889039930029845348141909227201733095467989762535317 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanH0) + (((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F01AtanUp - q11EdgeS004G009082F01AtanDown)) = N3.frac (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082F01AtanSeries.lo = N3.frac (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_013d649b1dc3bc24
  have hBridge53 : q11EdgeS004G009082F01AtanSeries.hi = N3.frac (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54d9a13fedce87bb
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanH0) - (((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) / (13 : Rat))) = q11EdgeS004G009082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082F01AtanDown * q11EdgeS004G009082F01AtanH0) + (((-q11EdgeS004G009082F01AtanDown) * q11EdgeS004G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F01AtanUp - q11EdgeS004G009082F01AtanDown)) = q11EdgeS004G009082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4d535993d9b15396 : q11EdgeS004G009082F01AtanShifted.lo = N3.frac (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_234815169751f309 : q11EdgeS004G009082F01AtanShifted.hi = N3.frac (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanShifted_exact : atanS q11EdgeS004G009082F01AtanReduced = q11EdgeS004G009082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082F01AtanReduced q11EdgeS004G009082F01AtanRatio q11EdgeS004G009082F01AtanIndex q11EdgeS004G009082F01AtanSeries q11EdgeS004G009082F01AtanShifted
    q11EdgeS004G009082F01AtanIndex_exact q11EdgeS004G009082F01AtanRatio_exact q11EdgeS004G009082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082F01AtanSeries.lo = N3.frac (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_013d649b1dc3bc24
  have hBridge9 : q11EdgeS004G009082F01AtanSeries.hi = N3.frac (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_54d9a13fedce87bb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-144929753106962026980968392370423542785536384290746723478116514488250093750296163226498836229387620271892203455782733878355065546468468164555450021437542507 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082F01AtanSeries.lo) = N3.frac (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-144929753105054487245720783319745152355253760607129863229232783127054095088497605570550512047192414165439817590265120935403971969335634702056059070334070677 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082F01AtanSeries.hi) = N3.frac (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082F01AtanShifted.lo = N3.frac (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d535993d9b15396
  have hBridge21 : q11EdgeS004G009082F01AtanShifted.hi = N3.frac (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_234815169751f309
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082F01AtanSeries.lo) = q11EdgeS004G009082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082F01AtanSeries.hi) = q11EdgeS004G009082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_847152479e891e9f : q11EdgeS004G009082F01AtanPositive.lo = N3.frac (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ce4569f6b4c0d7e : q11EdgeS004G009082F01AtanPositive.hi = N3.frac (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F01AtanPositive_exact : atanP q11EdgeS004G009082F01AtanMagnitude = q11EdgeS004G009082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082F01AtanMagnitude q11EdgeS004G009082F01AtanReduced q11EdgeS004G009082F01AtanShifted q11EdgeS004G009082F01AtanPositive
    q11EdgeS004G009082F01AtanReduced_exact q11EdgeS004G009082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F01AtanMagnitude = N3.frac (315546773398447192669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (315546773398447192669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259472915967197192668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082F01AtanShifted.lo = N3.frac (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d535993d9b15396
  have hBridge24 : q11EdgeS004G009082F01AtanShifted.hi = N3.frac (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_234815169751f309
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (35172120766772265784515259708404545710061591961547369986268487915916804815582068858890310731510333720693005141138315409115039247908196841828660017483964537589036159538811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F01AtanShifted.hi) = N3.frac (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (35172120766590348618812274043201111806797248377642328626306418358540891508843433870099556557005806865211550085003810383115456798207670258130188868271071636510681440774533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F01AtanShifted.lo) = N3.frac (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082F01AtanPositive.lo = N3.frac (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_847152479e891e9f
  have hBridge46 : q11EdgeS004G009082F01AtanPositive.hi = N3.frac (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ce4569f6b4c0d7e
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F01AtanShifted.hi) = q11EdgeS004G009082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F01AtanShifted.lo) = q11EdgeS004G009082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082F01AtanValue_exact : atanI q11EdgeS004G009082F01AtanArgument = q11EdgeS004G009082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082F01AtanArgument q11EdgeS004G009082F01AtanMagnitude q11EdgeS004G009082F01AtanPositive q11EdgeS004G009082F01AtanValue
    q11EdgeS004G009082F01AtanMagnitude_exact q11EdgeS004G009082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F01AtanArgument = N3.frac (315546773398447192669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (315546773398447192669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315546773398447192669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F01AtanPositive.lo = N3.frac (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_847152479e891e9f
  have hBridge10 : q11EdgeS004G009082F01AtanPositive.hi = N3.frac (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ce4569f6b4c0d7e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1533740021746 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153902297125194385573749197575260134416264612316010259525386455131431169937261116592035630420382547771639089823313975202250402133713418171095992956170372440225656428560384 rfl
  have hInt13 : (278974105612086470787383728842287165131537702932277588752443837478405801984883177080354019071276766858282103718424579209079258921847284052907448000889176523384880394987909 : Int) * 1099511627776 < ((1533740021746 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46089402002249340737481447354209271795213579095678452283254576330008645138488348095351659766277001868744062692047818686923576980204506538766180879093627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G009082F01AtanPositive.lo) = N3.frac (1533740021746) 1099511627776 := root129_rdn_cert (1533740021746 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1533740021748 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153930638079702740600058777760295694145236018886694158035823485065463968798297884425756414692793507131029574369970059312083625009687270692909691624544971359772639003410431 rfl
  have hInt17 : (278974105612268387954086673003127817666358199740829977143463297992840158850665017226451972321160041037200495225492381983280757134124619606051789045671659048012545982928507 : Int) * 1099511627776 ≤ (1533740021748 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46061061047740985711171867169173712066242172524994553772817546395975846277451580261630875493866042509353578145391734577090354104230654016952482210719028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G009082F01AtanPositive.hi) = N3.frac (1533740021748) 1099511627776 := root129_rup_cert (1533740021748 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082F01AtanValue.lo = N3.frac (766870010873) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G009082F01AtanValue.hi = N3.frac (383435005437) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1533740021746 : Int) * 549755813888 = (766870010873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082F01AtanPositive.lo) = q11EdgeS004G009082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1533740021748 : Int) * 274877906944 = (383435005437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082F01AtanPositive.hi) = q11EdgeS004G009082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082F01 : EV := ⟨⟨((2287600549689 : Rat) / 1099511627776), ((35743758589 : Rat) / 17179869184)⟩, ⟨((181122120569 : Rat) / 137438953472), ((2897953929107 : Rat) / 2199023255552)⟩, ⟨((766870010873 : Rat) / 549755813888), ((383435005437 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G009082F01AtU_exact : edge q11EdgeS004G009082F01U q11EdgeS004G009082Y = q11EdgeS004G009082F01 := by
  refine q11Edge082_exact q11EdgeS004G009082F01U q11EdgeS004G009082Y q11EdgeS004G009082F01LogArgument q11EdgeS004G009082F01AtanArgument q11EdgeS004G009082F01LogValue q11EdgeS004G009082F01AtanValue q11EdgeS004G009082F01
    q11EdgeS004G009082F01LogArgument_exact q11EdgeS004G009082F01AtanArgument_exact q11EdgeS004G009082F01LogValue_exact q11EdgeS004G009082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F01U = N3.frac (315546773398447192669) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (315546773398447192669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315546773398447192669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082F01LogValue.lo = N3.frac (181122120569) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G009082F01LogValue.hi = N3.frac (2897953929107) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (181122120569 : Int) * (137438953472 : Int) = (181122120569 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) = N3.frac (181122120569) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2897953929107 : Int) * (2199023255552 : Int) = (2897953929107 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) = N3.frac (2897953929107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082F01AtanValue.lo = N3.frac (766870010873) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G009082F01AtanValue.hi = N3.frac (383435005437) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((181122120569 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (43683167097 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) - (1 : Rat)) = N3.frac (43683167097) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11792217243269307327221596160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (315546773398447192669 : Int) * (43683167097 : Int) * (11792217243269307327221596160000 : Int) = (13784082429283563277690480411893 : Int) * 85799672839270405000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) - (1 : Rat))) = N3.frac (13784082429283563277690480411893) (11792217243269307327221596160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (766870010873 : Int) * (589610862163465366361079808 : Int) = (537516995724921741874765625 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.lo) = N3.frac (537516995724921741874765625) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11792217243269307327221596160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11792217243269307327221596160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((13784082429283563277690480411893 : Int) * 589610862163465366361079808 + (537516995724921741874765625 : Int) * 11792217243269307327221596160000) * (11792217243269307327221596160000 : Int) = (24534422343781998115185792911893 : Int) * 11792217243269307327221596160000 * 589610862163465366361079808 := rfl
  have hBridge57 : ((q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.lo)) = N3.frac (24534422343781998115185792911893) (11792217243269307327221596160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2897953929107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (698930673555 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) - (1 : Rat)) = N3.frac (698930673555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (315546773398447192669 : Int) * (698930673555 : Int) * (37735095178461783447109107712000 : Int) = (44109063773896730552648605633659 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) - (1 : Rat))) = N3.frac (44109063773896730552648605633659) (37735095178461783447109107712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (383435005437 : Int) * (294805431081732683180539904 : Int) = (268758497862811332546328125 : Int) * 17159934567854081 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.hi) = N3.frac (268758497862811332546328125) (294805431081732683180539904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (37735095178461783447109107712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((44109063773896730552648605633659 : Int) * 294805431081732683180539904 + (268758497862811332546328125 : Int) * 37735095178461783447109107712000) * (37735095178461783447109107712000 : Int) = (78510151500336581118578605633659 : Int) * 37735095178461783447109107712000 * 294805431081732683180539904 := rfl
  have hBridge77 : ((q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.hi)) = N3.frac (78510151500336581118578605633659) (37735095178461783447109107712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11792217243269307327221596160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2287600549689 : Int) * 11792217243269307327221596160000 ≤ (24534422343781998115185792911893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638142499296340496743785299968 rfl
  have hInt80 : (24534422343781998115185792911893 : Int) * 1099511627776 < ((2287600549689 : Int)+1) * 11792217243269307327221596160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11154074743972966830477810860031 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.lo))) = N3.frac (2287600549689) 1099511627776 := root129_rdn_cert (2287600549689 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (37735095178461783447109107712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2287600549696 : Int)-1) * 37735095178461783447109107712000 < (78510151500336581118578605633659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33122979410182795060607277072383 rfl
  have hInt84 : (78510151500336581118578605633659 : Int) * 1099511627776 ≤ (2287600549696 : Int) * 37735095178461783447109107712000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4612115768278988386501830639616 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.hi))) = N3.frac (2287600549696) 1099511627776 := root129_rup_cert (2287600549696 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082F01.g.lo = N3.frac (2287600549689) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2287600549689 : Int) * 1099511627776 = (2287600549689 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.lo))) = q11EdgeS004G009082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082F01.g.hi = N3.frac (35743758589) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2287600549696 : Int) * 17179869184 = (35743758589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F01AtanValue.hi))) = q11EdgeS004G009082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082F01.l.lo = N3.frac (181122120569) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (181122120569 : Int) * 137438953472 = (181122120569 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.lo) = q11EdgeS004G009082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082F01.l.hi = N3.frac (2897953929107) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2897953929107 : Int) * 2199023255552 = (2897953929107 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F01LogValue.hi) = q11EdgeS004G009082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082F01.a.lo = N3.frac (766870010873) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (766870010873 : Int) * 549755813888 = (766870010873 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G009082F01AtanValue.lo = q11EdgeS004G009082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082F01.a.hi = N3.frac (383435005437) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (383435005437 : Int) * 274877906944 = (383435005437 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G009082F01AtanValue.hi = q11EdgeS004G009082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082F01_exact : edge (q11EdgeS004G009082X + frequencyEdge 1) q11EdgeS004G009082Y = q11EdgeS004G009082F01 := by
  rw [q11EdgeS004G009082F01U_exact]
  exact q11EdgeS004G009082F01AtU_exact

end Li2Lean.P0.Q11Data
end
