/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082P03U : Rat := ((2161098782426392721151 : Rat) / 1334689393154808151250)
def q11EdgeS004G001082P03LogArgument : Rat := ((5225497505708748887310650478814554442764801 : Rat) / 1781395776199950043870594946193442876562500)
def q11EdgeS004G001082P03AtanArgument : Rat := ((720366260808797573717 : Rat) / 248361197162500000000)
theorem q11EdgeS004G001082P03U_exact : q11EdgeS004G001082X - pinnedEdge 3 = q11EdgeS004G001082P03U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (20 : Int) * 5338757572619232605000) * (1334689393154808151250 : Int) = (2161098782426392721151 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 3) = N3.frac (2161098782426392721151) (1334689393154808151250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P03U = N3.frac (2161098782426392721151) (1334689393154808151250) := rfl
  have hInt9 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2161098782426392721151 : Int) * 1334689393154808151250 = (2161098782426392721151 : Int) * 1334689393154808151250 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 3) = q11EdgeS004G001082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P03LogArgument_exact : q11EdgeS004G001082P03U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P03LogArgument := by
  have hBridge1 : q11EdgeS004G001082P03U = N3.frac (2161098782426392721151) (1334689393154808151250) := rfl
  have hInt2 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161098782426392721151 : Int) * (2161098782426392721151 : Int) * (1781395776199950043870594946193442876562500 : Int) = (4670347947404837104847994228814554442764801 : Int) * 1334689393154808151250 * 1334689393154808151250 := rfl
  have hBridge6 : (q11EdgeS004G001082P03U * q11EdgeS004G001082P03U) = N3.frac (4670347947404837104847994228814554442764801) (1781395776199950043870594946193442876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03U ^ 2) = (q11EdgeS004G001082P03U * q11EdgeS004G001082P03U) := pow_two q11EdgeS004G001082P03U
  have hBridge8 : (q11EdgeS004G001082P03U ^ 2) = N3.frac (4670347947404837104847994228814554442764801) (1781395776199950043870594946193442876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4670347947404837104847994228814554442764801 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 1781395776199950043870594946193442876562500) * (1781395776199950043870594946193442876562500 : Int) = (5225497505708748887310650478814554442764801 : Int) * 1781395776199950043870594946193442876562500 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P03U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (5225497505708748887310650478814554442764801) (1781395776199950043870594946193442876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P03LogArgument = N3.frac (5225497505708748887310650478814554442764801) (1781395776199950043870594946193442876562500) := rfl
  have hInt23 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5225497505708748887310650478814554442764801 : Int) * 1781395776199950043870594946193442876562500 = (5225497505708748887310650478814554442764801 : Int) * 1781395776199950043870594946193442876562500 := rfl
  have hBridge26 : ((q11EdgeS004G001082P03U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P03AtanArgument_exact : q11EdgeS004G001082P03U / q11EdgeS004G001082Y = q11EdgeS004G001082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P03U = N3.frac (2161098782426392721151) (1334689393154808151250) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (248361197162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2161098782426392721151 : Int) * 1067751514523846521 * (248361197162500000000 : Int) = (720366260808797573717 : Int) * 1334689393154808151250 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P03U / q11EdgeS004G001082Y) = N3.frac (720366260808797573717) (248361197162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P03AtanArgument = N3.frac (720366260808797573717) (248361197162500000000) := rfl
  have hInt10 : (248361197162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (248361197162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (720366260808797573717 : Int) * 248361197162500000000 = (720366260808797573717 : Int) * 248361197162500000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P03U / q11EdgeS004G001082Y) = q11EdgeS004G001082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P03LogK : Int := 2
def q11EdgeS004G001082P03LogDown : Rat := ((806319312249 : Rat) / 1099511627776)
def q11EdgeS004G001082P03LogUp : Rat := ((403159656125 : Rat) / 549755813888)
def q11EdgeS004G001082P03LogY : Rat := ((-293192315527 : Rat) / 1905830940025)
theorem q11EdgeS004G001082P03LogK_exact : logRed q11EdgeS004G001082P03LogArgument = q11EdgeS004G001082P03LogK := by
  have hBridge1 : q11EdgeS004G001082P03LogArgument = N3.frac (5225497505708748887310650478814554442764801) (1781395776199950043870594946193442876562500) := rfl
  have hInt2 : (1781395776199950043870594946193442876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-663207129983955671024720282999010946974799 : Int) * 5225497505708748887310650478814554442764801 + (1945433603133472811214877197468121482502996 : Int) * 1781395776199950043870594946193442876562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P03LogArgument.num = (5225497505708748887310650478814554442764801 : Int) ∧ q11EdgeS004G001082P03LogArgument.den = (1781395776199950043870594946193442876562500 : Nat) := N3.canonical hInt2 (-663207129983955671024720282999010946974799) (1945433603133472811214877197468121482502996) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5225497505708748887310650478814554442764801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5225497505708748887310650478814554442764801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5225497505708748887310650478814554442764801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1781395776199950043870594946193442876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1781395776199950043870594946193442876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1781395776199950043870594946193442876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3562791552399900087741189892386885753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5225497505708748887310650478814554442764801 : Int) * 1 * (3562791552399900087741189892386885753125000 : Int) = (5225497505708748887310650478814554442764801 : Int) * 1781395776199950043870594946193442876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P03LogArgument / pow2z (1 : Int)) = N3.frac (5225497505708748887310650478814554442764801) (3562791552399900087741189892386885753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3562791552399900087741189892386885753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3562791552399900087741189892386885753124999 rfl
  have hInt41 : (4 : Int) * 3562791552399900087741189892386885753125000 < (5225497505708748887310650478814554442764801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425326307526646310967191866896120315794402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G001082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5225497505708748887310650478814554442764801 : Int) - (Nat.log2 1781395776199950043870594946193442876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G001082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G001082P03LogDown_exact : rdn (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK) = q11EdgeS004G001082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogArgument = N3.frac (5225497505708748887310650478814554442764801) (1781395776199950043870594946193442876562500) := rfl
  have hInt10 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5225497505708748887310650478814554442764801 : Int) * 1 * (7125583104799800175482379784773771506250000 : Int) = (5225497505708748887310650478814554442764801 : Int) * 1781395776199950043870594946193442876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK) = N3.frac (5225497505708748887310650478814554442764801) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7125583104799800175482379784773771506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (806319312249 : Int) * 7125583104799800175482379784773771506250000 ≤ (5225497505708748887310650478814554442764801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5985373323780119066176475231126168370462576 rfl
  have hInt18 : (5225497505708748887310650478814554442764801 : Int) * 1099511627776 < ((806319312249 : Int)+1) * 7125583104799800175482379784773771506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1140209781019681109305904553647603135787423 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK)) = N3.frac (806319312249) 1099511627776 := root129_rdn_cert (806319312249 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P03LogDown = N3.frac (806319312249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806319312249 : Int) * 1099511627776 = (806319312249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK)) = q11EdgeS004G001082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P03LogUp_exact : rup (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK) = q11EdgeS004G001082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogArgument = N3.frac (5225497505708748887310650478814554442764801) (1781395776199950043870594946193442876562500) := rfl
  have hInt10 : (1781395776199950043870594946193442876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5225497505708748887310650478814554442764801 : Int) * 1 * (7125583104799800175482379784773771506250000 : Int) = (5225497505708748887310650478814554442764801 : Int) * 1781395776199950043870594946193442876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK) = N3.frac (5225497505708748887310650478814554442764801) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7125583104799800175482379784773771506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((806319312250 : Int)-1) * 7125583104799800175482379784773771506250000 < (5225497505708748887310650478814554442764801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5985373323780119066176475231126168370462575 rfl
  have hInt18 : (5225497505708748887310650478814554442764801 : Int) * 1099511627776 ≤ (806319312250 : Int) * 7125583104799800175482379784773771506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140209781019681109305904553647603135787424 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK)) = N3.frac (806319312250) 1099511627776 := root129_rup_cert (806319312250 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P03LogUp = N3.frac (403159656125) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806319312250 : Int) * 549755813888 = (403159656125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P03LogArgument / pow2z q11EdgeS004G001082P03LogK)) = q11EdgeS004G001082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P03LogY_exact : logCoordinate q11EdgeS004G001082P03LogDown = q11EdgeS004G001082P03LogY := by
  have hBridge1 : q11EdgeS004G001082P03LogDown = N3.frac (806319312249) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((806319312249 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-293192315527 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P03LogDown - (1 : Rat)) = N3.frac (-293192315527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((806319312249 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1905830940025 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P03LogDown + (1 : Rat)) = N3.frac (1905830940025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-293192315527 : Int) * 1099511627776 * (1905830940025 : Int) = (-293192315527 : Int) * 1099511627776 * (1905830940025 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P03LogDown - (1 : Rat)) / (q11EdgeS004G001082P03LogDown + (1 : Rat))) = N3.frac (-293192315527) (1905830940025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P03LogDown = ((q11EdgeS004G001082P03LogDown - (1 : Rat)) / (q11EdgeS004G001082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P03LogDown = N3.frac (-293192315527) (1905830940025) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt23 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-293192315527 : Int) * 1905830940025 = (-293192315527 : Int) * 1905830940025 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P03LogDown = q11EdgeS004G001082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P03LogH0 : Rat := ((441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012 : Rat) / 438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125)
def q11EdgeS004G001082P03LogH1 : Rat := ((40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303 : Rat) / 120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125)
def q11EdgeS004G001082P03LogH2 : Rat := ((6755930684179005797095271531493130129522344410564034296817498267927826814432 : Rat) / 33207751746203463894232300622492059087594087615227895369157714145872314453125)
def q11EdgeS004G001082P03LogH3 : Rat := ((1330595949734453678773807979331179187606537904208783 : Rat) / 9142621221466916854792885850848851008258089020703125)
def q11EdgeS004G001082P03LogH4 : Rat := ((40727762896479081944596436 : Rat) / 359586965623700939553061875)
def q11EdgeS004G001082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P03LogP1 : Rat := ((85961733884083925287729 : Rat) / 3632191571956575147000625)
def q11EdgeS004G001082P03LogP2 : Rat := ((7389419692358062451955803900872792395437977441 : Rat) / 13192815615392376413842548125323017327933750390625)
def q11EdgeS004G001082P03LogP3 : Rat := ((635207329152293072110708839309889437313790562106452126247709736121489 : Rat) / 47918833688605287004664214462470503733902002330776183793878375390869140625)
def q11EdgeS004G001082P03LogP4 : Rat := ((54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481 : Rat) / 174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625)
def q11EdgeS004G001082P03LogP5 : Rat := ((4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649 : Rat) / 632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625)
def q11EdgeS004G001082P03LogP6 : Rat := ((403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121 : Rat) / 2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625)
theorem q11EdgeS004G001082P03LogH6_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 6 0 = q11EdgeS004G001082P03LogH6 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P03LogH5_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 5 1 = q11EdgeS004G001082P03LogH5 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85961733884083925287729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3632191571956575147000625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH6)) = q11EdgeS004G001082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 5 0 q11EdgeS004G001082P03LogH6 q11EdgeS004G001082P03LogH5 q11EdgeS004G001082P03LogH6_exact hBridge32
theorem q11EdgeS004G001082P03LogH4_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 4 2 = q11EdgeS004G001082P03LogH4 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH4 = N3.frac (40727762896479081944596436) (359586965623700939553061875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39954107291522326617006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85961733884083925287729 : Int) * (1 : Int) * (39954107291522326617006875 : Int) = (85961733884083925287729 : Int) * 3632191571956575147000625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH5) = N3.frac (85961733884083925287729) (39954107291522326617006875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39954107291522326617006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359586965623700939553061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39954107291522326617006875 + (85961733884083925287729 : Int) * 9) * (359586965623700939553061875 : Int) = (40727762896479081944596436 : Int) * 9 * 39954107291522326617006875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH5)) = N3.frac (40727762896479081944596436) (359586965623700939553061875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359586965623700939553061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359586965623700939553061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40727762896479081944596436 : Int) * 359586965623700939553061875 = (40727762896479081944596436 : Int) * 359586965623700939553061875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH5)) = q11EdgeS004G001082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 4 1 q11EdgeS004G001082P03LogH5 q11EdgeS004G001082P03LogH4 q11EdgeS004G001082P03LogH5_exact hBridge32
theorem q11EdgeS004G001082P03LogH3_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 3 3 = q11EdgeS004G001082P03LogH3 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH3 = N3.frac (1330595949734453678773807979331179187606537904208783) (9142621221466916854792885850848851008258089020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P03LogH4 = N3.frac (40727762896479081944596436) (359586965623700939553061875) := rfl
  have hInt19 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359586965623700939553061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1306088745923845264970412264406978715465441288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85961733884083925287729 : Int) * (40727762896479081944596436 : Int) * (1306088745923845264970412264406978715465441288671875 : Int) = (3501029115801201971913673560600067448728087933844 : Int) * 3632191571956575147000625 * 359586965623700939553061875 := rfl
  have hBridge23 : ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH4) = N3.frac (3501029115801201971913673560600067448728087933844) (1306088745923845264970412264406978715465441288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1306088745923845264970412264406978715465441288671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9142621221466916854792885850848851008258089020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1306088745923845264970412264406978715465441288671875 + (3501029115801201971913673560600067448728087933844 : Int) * 7) * (9142621221466916854792885850848851008258089020703125 : Int) = (1330595949734453678773807979331179187606537904208783 : Int) * 7 * 1306088745923845264970412264406978715465441288671875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH4)) = N3.frac (1330595949734453678773807979331179187606537904208783) (9142621221466916854792885850848851008258089020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9142621221466916854792885850848851008258089020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9142621221466916854792885850848851008258089020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1330595949734453678773807979331179187606537904208783 : Int) * 9142621221466916854792885850848851008258089020703125 = (1330595949734453678773807979331179187606537904208783 : Int) * 9142621221466916854792885850848851008258089020703125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH4)) = q11EdgeS004G001082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 3 2 q11EdgeS004G001082P03LogH4 q11EdgeS004G001082P03LogH3 q11EdgeS004G001082P03LogH4_exact hBridge32
theorem q11EdgeS004G001082P03LogH2_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 2 4 = q11EdgeS004G001082P03LogH2 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH2 = N3.frac (6755930684179005797095271531493130129522344410564034296817498267927826814432) (33207751746203463894232300622492059087594087615227895369157714145872314453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P03LogH3 = N3.frac (1330595949734453678773807979331179187606537904208783) (9142621221466916854792885850848851008258089020703125) := rfl
  have hInt19 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9142621221466916854792885850848851008258089020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85961733884083925287729 : Int) * (1330595949734453678773807979331179187606537904208783 : Int) * (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) = (114380334938313018248811406994718312003526887518455222985955438753363923807 : Int) * 3632191571956575147000625 * 9142621221466916854792885850848851008258089020703125 := rfl
  have hBridge23 : ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH3) = N3.frac (114380334938313018248811406994718312003526887518455222985955438753363923807) (33207751746203463894232300622492059087594087615227895369157714145872314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33207751746203463894232300622492059087594087615227895369157714145872314453125 + (114380334938313018248811406994718312003526887518455222985955438753363923807 : Int) * 5) * (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) = (6755930684179005797095271531493130129522344410564034296817498267927826814432 : Int) * 5 * 33207751746203463894232300622492059087594087615227895369157714145872314453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH3)) = N3.frac (6755930684179005797095271531493130129522344410564034296817498267927826814432) (33207751746203463894232300622492059087594087615227895369157714145872314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6755930684179005797095271531493130129522344410564034296817498267927826814432 : Int) * 33207751746203463894232300622492059087594087615227895369157714145872314453125 = (6755930684179005797095271531493130129522344410564034296817498267927826814432 : Int) * 33207751746203463894232300622492059087594087615227895369157714145872314453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH3)) = q11EdgeS004G001082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 2 3 q11EdgeS004G001082P03LogH3 q11EdgeS004G001082P03LogH2 q11EdgeS004G001082P03LogH3_exact hBridge32
theorem q11EdgeS004G001082P03LogH1_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 1 5 = q11EdgeS004G001082P03LogH1 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH1 = N3.frac (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303) (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P03LogH2 = N3.frac (6755930684179005797095271531493130129522344410564034296817498267927826814432) (33207751746203463894232300622492059087594087615227895369157714145872314453125) := rfl
  have hInt19 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33207751746203463894232300622492059087594087615227895369157714145872314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85961733884083925287729 : Int) * (6755930684179005797095271531493130129522344410564034296817498267927826814432 : Int) * (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) = (580751515612712738776143934474595957023888165683807356356466075707782213471780836611894887089704928 : Int) * 3632191571956575147000625 * 33207751746203463894232300622492059087594087615227895369157714145872314453125 := rfl
  have hBridge23 : ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH2) = N3.frac (580751515612712738776143934474595957023888165683807356356466075707782213471780836611894887089704928) (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 + (580751515612712738776143934474595957023888165683807356356466075707782213471780836611894887089704928 : Int) * 3) * (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) = (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303 : Int) * 3 * 120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH2)) = N3.frac (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303) (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303 : Int) * 120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 = (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303 : Int) * 120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH2)) = q11EdgeS004G001082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 1 4 q11EdgeS004G001082P03LogH2 q11EdgeS004G001082P03LogH1 q11EdgeS004G001082P03LogH2_exact hBridge32
theorem q11EdgeS004G001082P03LogH0_exact : hsum (q11EdgeS004G001082P03LogY ^ 2) 0 6 = q11EdgeS004G001082P03LogH0 := by
  have hBridge1 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt2 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge6 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge8 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P03LogH0 = N3.frac (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012) (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P03LogH1 = N3.frac (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303) (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125) := rfl
  have hInt19 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (85961733884083925287729 : Int) * (40786390187674867010715556550584443496169096106151577548930410224466802916398318110593375447392439303 : Int) * (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) = (3506068819405318744222149124143669029697606583105349858727891537223249259345993701078372886721851529755452177423283443212887 : Int) * 3632191571956575147000625 * 120616916016186462815818237848329542617435623821403310577721832446277062108779611821944441680908203125 := rfl
  have hBridge23 : ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH1) = N3.frac (3506068819405318744222149124143669029697606583105349858727891537223249259345993701078372886721851529755452177423283443212887) (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 + (3506068819405318744222149124143669029697606583105349858727891537223249259345993701078372886721851529755452177423283443212887 : Int) * 1) * (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) = (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012 : Int) * 1 * 438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH1)) = N3.frac (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012) (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012 : Int) * 438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 = (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012 : Int) * 438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P03LogY ^ 2) * q11EdgeS004G001082P03LogH1)) = q11EdgeS004G001082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 0 5 q11EdgeS004G001082P03LogH1 q11EdgeS004G001082P03LogH0 q11EdgeS004G001082P03LogH1_exact hBridge32
theorem q11EdgeS004G001082P03LogP0_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P03LogP0 := by
  have hBridge1 : q11EdgeS004G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P03LogP1_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P03LogP1 := by
  have hBridge1 : q11EdgeS004G001082P03LogP1 = N3.frac (85961733884083925287729) (3632191571956575147000625) := rfl
  have hBridge2 : q11EdgeS004G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt4 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge8 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge10 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (85961733884083925287729 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1 * 3632191571956575147000625 := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogP0 * (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85961733884083925287729 : Int) * 3632191571956575147000625 = (85961733884083925287729 : Int) * 3632191571956575147000625 := rfl
  have hBridge19 : (q11EdgeS004G001082P03LogP0 * (q11EdgeS004G001082P03LogY ^ 2)) = q11EdgeS004G001082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 0 q11EdgeS004G001082P03LogP0 q11EdgeS004G001082P03LogP1 q11EdgeS004G001082P03LogP0_exact hBridge19
theorem q11EdgeS004G001082P03LogP2_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P03LogP2 := by
  have hBridge1 : q11EdgeS004G001082P03LogP2 = N3.frac (7389419692358062451955803900872792395437977441) (13192815615392376413842548125323017327933750390625) := rfl
  have hBridge2 : q11EdgeS004G001082P03LogP1 = N3.frac (85961733884083925287729) (3632191571956575147000625) := rfl
  have hBridge3 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt4 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge8 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge10 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge9.trans hBridge8
  have hInt11 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13192815615392376413842548125323017327933750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85961733884083925287729 : Int) * (85961733884083925287729 : Int) * (13192815615392376413842548125323017327933750390625 : Int) = (7389419692358062451955803900872792395437977441 : Int) * 3632191571956575147000625 * 3632191571956575147000625 := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogP1 * (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (7389419692358062451955803900872792395437977441) (13192815615392376413842548125323017327933750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13192815615392376413842548125323017327933750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13192815615392376413842548125323017327933750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7389419692358062451955803900872792395437977441 : Int) * 13192815615392376413842548125323017327933750390625 = (7389419692358062451955803900872792395437977441 : Int) * 13192815615392376413842548125323017327933750390625 := rfl
  have hBridge19 : (q11EdgeS004G001082P03LogP1 * (q11EdgeS004G001082P03LogY ^ 2)) = q11EdgeS004G001082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 1 q11EdgeS004G001082P03LogP1 q11EdgeS004G001082P03LogP2 q11EdgeS004G001082P03LogP1_exact hBridge19
theorem q11EdgeS004G001082P03LogP3_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P03LogP3 := by
  have hBridge1 : q11EdgeS004G001082P03LogP3 = N3.frac (635207329152293072110708839309889437313790562106452126247709736121489) (47918833688605287004664214462470503733902002330776183793878375390869140625) := rfl
  have hBridge2 : q11EdgeS004G001082P03LogP2 = N3.frac (7389419692358062451955803900872792395437977441) (13192815615392376413842548125323017327933750390625) := rfl
  have hBridge3 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt4 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge8 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge10 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge9.trans hBridge8
  have hInt11 : (13192815615392376413842548125323017327933750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47918833688605287004664214462470503733902002330776183793878375390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7389419692358062451955803900872792395437977441 : Int) * (85961733884083925287729 : Int) * (47918833688605287004664214462470503733902002330776183793878375390869140625 : Int) = (635207329152293072110708839309889437313790562106452126247709736121489 : Int) * 13192815615392376413842548125323017327933750390625 * 3632191571956575147000625 := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogP2 * (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (635207329152293072110708839309889437313790562106452126247709736121489) (47918833688605287004664214462470503733902002330776183793878375390869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47918833688605287004664214462470503733902002330776183793878375390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47918833688605287004664214462470503733902002330776183793878375390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (635207329152293072110708839309889437313790562106452126247709736121489 : Int) * 47918833688605287004664214462470503733902002330776183793878375390869140625 = (635207329152293072110708839309889437313790562106452126247709736121489 : Int) * 47918833688605287004664214462470503733902002330776183793878375390869140625 := rfl
  have hBridge19 : (q11EdgeS004G001082P03LogP2 * (q11EdgeS004G001082P03LogY ^ 2)) = q11EdgeS004G001082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 2 q11EdgeS004G001082P03LogP2 q11EdgeS004G001082P03LogP3 q11EdgeS004G001082P03LogP2_exact hBridge19
theorem q11EdgeS004G001082P03LogP4_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P03LogP4 := by
  have hBridge1 : q11EdgeS004G001082P03LogP4 = N3.frac (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481) (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625) := rfl
  have hBridge2 : q11EdgeS004G001082P03LogP3 = N3.frac (635207329152293072110708839309889437313790562106452126247709736121489) (47918833688605287004664214462470503733902002330776183793878375390869140625) := rfl
  have hBridge3 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt4 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge8 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge10 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge9.trans hBridge8
  have hInt11 : (47918833688605287004664214462470503733902002330776183793878375390869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (635207329152293072110708839309889437313790562106452126247709736121489 : Int) * (85961733884083925287729 : Int) * (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 : Int) = (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481 : Int) * 47918833688605287004664214462470503733902002330776183793878375390869140625 * 3632191571956575147000625 := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogP3 * (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481) (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481 : Int) * 174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 = (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481 : Int) * 174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 := rfl
  have hBridge19 : (q11EdgeS004G001082P03LogP3 * (q11EdgeS004G001082P03LogY ^ 2)) = q11EdgeS004G001082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 3 q11EdgeS004G001082P03LogP3 q11EdgeS004G001082P03LogP4 q11EdgeS004G001082P03LogP3_exact hBridge19
theorem q11EdgeS004G001082P03LogP5_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P03LogP5 := by
  have hBridge1 : q11EdgeS004G001082P03LogP5 = N3.frac (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649) (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625) := rfl
  have hBridge2 : q11EdgeS004G001082P03LogP4 = N3.frac (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481) (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625) := rfl
  have hBridge3 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt4 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge8 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge10 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge9.trans hBridge8
  have hInt11 : (174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54603523389809122331024251237100258604511790199927349937676024439974002584564546628824908481 : Int) * (85961733884083925287729 : Int) * (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 : Int) = (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649 : Int) * 174050383861740927584153301368440898437858043032328009491662095882073682696651676510742340087890625 * 3632191571956575147000625 := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogP4 * (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649) (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649 : Int) * 632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 = (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649 : Int) * 632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 := rfl
  have hBridge19 : (q11EdgeS004G001082P03LogP4 * (q11EdgeS004G001082P03LogY ^ 2)) = q11EdgeS004G001082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 4 q11EdgeS004G001082P03LogP4 q11EdgeS004G001082P03LogP5 q11EdgeS004G001082P03LogP4_exact hBridge19
theorem q11EdgeS004G001082P03LogP6_exact : (q11EdgeS004G001082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P03LogP6 := by
  have hBridge1 : q11EdgeS004G001082P03LogP6 = N3.frac (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121) (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625) := rfl
  have hBridge2 : q11EdgeS004G001082P03LogP5 = N3.frac (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649) (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625) := rfl
  have hBridge3 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hInt4 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge8 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge10 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge9.trans hBridge8
  have hInt11 : (632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4693813546768123987786615354011990387456974134309597971485952183594541272621375417584345475704373237613430017329649 : Int) * (85961733884083925287729 : Int) * (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 : Int) = (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121 : Int) * 632184337358422098084943051371915183924446800593938480023128212151661109940361785845644248537796935641439056491851806640625 * 3632191571956575147000625 := rfl
  have hBridge15 : (q11EdgeS004G001082P03LogP5 * (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121) (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121 : Int) * 2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 = (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121 : Int) * 2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 := rfl
  have hBridge19 : (q11EdgeS004G001082P03LogP5 * (q11EdgeS004G001082P03LogY ^ 2)) = q11EdgeS004G001082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03LogY ^ 2) 5 q11EdgeS004G001082P03LogP5 q11EdgeS004G001082P03LogP6 q11EdgeS004G001082P03LogP5_exact hBridge19
def q11EdgeS004G001082P03LogPositive : QI := ⟨((1183242526443 : Rat) / 1099511627776), ((147905315821 : Rat) / 137438953472)⟩
theorem q11EdgeS004G001082P03LogPositive_exact : logPos q11EdgeS004G001082P03LogArgument q11EdgeS004G001082P03LogK = q11EdgeS004G001082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P03LogArgument q11EdgeS004G001082P03LogK q11EdgeS004G001082P03LogDown q11EdgeS004G001082P03LogUp q11EdgeS004G001082P03LogY q11EdgeS004G001082P03LogH0 q11EdgeS004G001082P03LogP6 q11EdgeS004G001082P03LogPositive
    q11EdgeS004G001082P03LogDown_exact q11EdgeS004G001082P03LogUp_exact q11EdgeS004G001082P03LogY_exact q11EdgeS004G001082P03LogH0_exact q11EdgeS004G001082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P03LogDown = N3.frac (806319312249) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P03LogUp = N3.frac (403159656125) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P03LogY = N3.frac (-293192315527) (1905830940025) := rfl
  have hBridge7 : q11EdgeS004G001082P03LogH0 = N3.frac (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012) (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125) := rfl
  have hBridge8 : q11EdgeS004G001082P03LogP6 = N3.frac (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121) (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (806319312249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806319312248 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1905830940025 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1905830940024 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-293192315527 : Int) * 1 < (0 : Int) * 1905830940025 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293192315526 rfl
  have hBridge16 : q11EdgeS004G001082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082P03LogY) = N3.frac (293192315527) (1905830940025) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-293192315527) (1905830940025))
  have hInt18 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-293192315527 : Int) * (441609814608791832717087683724880891489339239394704716514755742558324398448016711292109837123415127929272718326276585445166012 : Int) * (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) = (-129476604104600869086248973891190860998035399233354453737389353423495429230193384724525131231428906227644396971150679974911289147200268324 : Int) * 1905830940025 * 438103745789386513972865534600737222459641632811599366656027851021101149188670717591031464236693276399517266148853302001953125 := rfl
  have hBridge22 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0) = N3.frac (-129476604104600869086248973891190860998035399233354453737389353423495429230193384724525131231428906227644396971150679974911289147200268324) (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-129476604104600869086248973891190860998035399233354453737389353423495429230193384724525131231428906227644396971150679974911289147200268324 : Int) * (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) = (-258953208209201738172497947782381721996070798466708907474778706846990858460386769449050262462857812455288793942301359949822578294400536648 : Int) * 1 * 834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) = N3.frac (-258953208209201738172497947782381721996070798466708907474778706846990858460386769449050262462857812455288793942301359949822578294400536648) (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4376196871690659093174317494122646830627421940603543962669731265577489541662800804024227247569070640082798237986772592540313119881821813238860666751861572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293192315527 : Int) * (403488351008789592144488688042367708007182967521176243638731285351025940706823076446223394668815213426911799317059110040605712248567577121 : Int) * (4376196871690659093174317494122646830627421940603543962669731265577489541662800804024227247569070640082798237986772592540313119881821813238860666751861572265625 : Int) = (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * 1905830940025 * 2296214622076212975964390718582592148841311778096388322994337345317014901662723258907035671325807497017365585722592190101210296821653842926025390625 := rfl
  have hBridge32 : ((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) = N3.frac (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767) (4376196871690659093174317494122646830627421940603543962669731265577489541662800804024227247569070640082798237986772592540313119881821813238860666751861572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1905830940025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-293192315527 : Int) * (-293192315527 : Int) * (3632191571956575147000625 : Int) = (85961733884083925287729 : Int) * 1905830940025 * 1905830940025 := rfl
  have hBridge37 : (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) = N3.frac (85961733884083925287729) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082P03LogY ^ 2) = (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogY) := pow_two q11EdgeS004G001082P03LogY
  have hBridge39 : (q11EdgeS004G001082P03LogY ^ 2) = N3.frac (85961733884083925287729) (3632191571956575147000625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3632191571956575147000625 - (85961733884083925287729 : Int) * 1) * (3632191571956575147000625 : Int) = (3546229838072491221712896 : Int) * 1 * 3632191571956575147000625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2)) = N3.frac (3546229838072491221712896) (3632191571956575147000625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4376196871690659093174317494122646830627421940603543962669731265577489541662800804024227247569070640082798237986772592540313119881821813238860666751861572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3632191571956575147000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4272627039688105647337647379912802980589666919753481112348678533770679360562809525740254443660911552817117992448270787511496773453993738240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3546229838072491221712896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * 3632191571956575147000625 * (4272627039688105647337647379912802980589666919753481112348678533770679360562809525740254443660911552817117992448270787511496773453993738240000000000000000000000 : Int) = (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * 4376196871690659093174317494122646830627421940603543962669731265577489541662800804024227247569070640082798237986772592540313119881821813238860666751861572265625 * (3546229838072491221712896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))) = N3.frac (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767) (4272627039688105647337647379912802980589666919753481112348678533770679360562809525740254443660911552817117992448270787511496773453993738240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4272627039688105647337647379912802980589666919753481112348678533770679360562809525740254443660911552817117992448270787511496773453993738240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * (2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 : Int) = (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * 1 * 4272627039688105647337647379912802980589666919753481112348678533770679360562809525740254443660911552817117992448270787511496773453993738240000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2)))) = N3.frac (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767) (2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G001082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((403159656125 : Int) * 1099511627776 - (806319312249 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082P03LogUp - q11EdgeS004G001082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (806319312249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (806319312249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (806319312249 : Int) = (1 : Int) * 1099511627776 * (806319312249 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082P03LogUp - q11EdgeS004G001082P03LogDown) / q11EdgeS004G001082P03LogDown) = N3.frac (1) (806319312249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-258953208209201738172497947782381721996070798466708907474778706846990858460386769449050262462857812455288793942301359949822578294400536648 : Int) * 2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 - (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * 834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125) * (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 : Int) = (-2782750284181918019430490300694634023288809622840571054264094061154051585744869970727418812867044044905152178798042347877553227125670197646096712325279199416599 : Int) * 834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 * 2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) = N3.frac (-2782750284181918019430490300694634023288809622840571054264094061154051585744869970727418812867044044905152178798042347877553227125670197646096712325279199416599) (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2782750284181918019430490300694634023288809622840571054264094061154051585744869970727418812867044044905152178798042347877553227125670197646096712325279199416599 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000) * (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 : Int) = (9655799137622865091343709448700216697210822324811729935884650310397783102149865039722439229622820336963871585827528963172042631503869948905776210522065481608937 : Int) * 8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogK : Rat) * L2.lo)) = N3.frac (9655799137622865091343709448700216697210822324811729935884650310397783102149865039722439229622820336963871585827528963172042631503869948905776210522065481608937) (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-258953208209201738172497947782381721996070798466708907474778706846990858460386769449050262462857812455288793942301359949822578294400536648 : Int) * 2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 + (118299683920437966850380567998600144990197792995888898279103529612604270560876864831185971377268319722320971218566497704735083767780593725042138257767 : Int) * 834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125) * (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) = (-13913751415941003372494056895757186260502842024614547965493136578047909684994970490080265741425409426680491465652730948207973232029477469983698625174626190256781 : Int) * 834951673666260135592964119151047183738266355685956304677752200144125859268852079786706798995569316058089138800687200130207538604736328125 * 2136313519844052823668823689956401490294833459876740556174339266885339680281404762870127221830455776408558996224135393755748386726996869120000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) = N3.frac (-13913751415941003372494056895757186260502842024614547965493136578047909684994970490080265741425409426680491465652730948207973232029477469983698625174626190256781) (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (806319312249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13913751415941003372494056895757186260502842024614547965493136578047909684994970490080265741425409426680491465652730948207973232029477469983698625174626190256781 : Int) * 806319312249 + (1 : Int) * 44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000) * (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) = (-13913751415885364640746960820881060293616749303147454523221589838070973616830532116423943908245940031562305716530860123676164166342048841503698625174626190256781 : Int) * 44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 * 806319312249 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogUp - q11EdgeS004G001082P03LogDown) / q11EdgeS004G001082P03LogDown)) = N3.frac (-13913751415885364640746960820881060293616749303147454523221589838070973616830532116423943908245940031562305716530860123676164166342048841503698625174626190256781) (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13913751415885364640746960820881060293616749303147454523221589838070973616830532116423943908245940031562305716530860123676164166342048841503698625174626190256781 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000) * (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Int) = (48278995693138550913213763093926643527475501030092219290114515025003022926002465185034530570775200877823358449913875574180974604647065577793407421304631083373939 : Int) * 44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogUp - q11EdgeS004G001082P03LogDown) / q11EdgeS004G001082P03LogDown)) + ((q11EdgeS004G001082P03LogK : Rat) * L2.hi)) = N3.frac (48278995693138550913213763093926643527475501030092219290114515025003022926002465185034530570775200877823358449913875574180974604647065577793407421304631083373939) (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1183242526443 : Int) * 8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 ≤ (9655799137622865091343709448700216697210822324811729935884650310397783102149865039722439229622820336963871585827528963172042631503869948905776210522065481608937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8430110305931791839009487825507603736427232892022118312365118950074583515454910419538404515788121658960206925515174326379217211660748691221076449503712339034112 rfl
  have hInt115 : (9655799137622865091343709448700216697210822324811729935884650310397783102149865039722439229622820336963871585827528963172042631503869948905776210522065481608937 : Int) * 1099511627776 < ((1183242526443 : Int)+1) * 8972516783345021859409059497816886259238300531482310335932224920918426657181900004054534331687914260915947784141368653774143224253386850304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542406477413230020399571672309282522811067639460192023567105970843843141726989584516129815899792601955740858626194327394926012592638159082923550496287660965887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogK : Rat) * L2.lo))) = N3.frac (1183242526443) 1099511627776 := root129_rdn_cert (1183242526443 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1183242526568 : Int)-1) * 44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 < (48278995693138550913213763093926643527475501030092219290114515025003022926002465185034530570775200877823358449913875574180974604647065577793407421304631083373939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3384455840416858019314213940722388525921753292035897079678436937640307690912009245823092225662370405538596590986581359107482618651491908373544047646039986929663 rfl
  have hInt119 : (48278995693138550913213763093926643527475501030092219290114515025003022926002465185034530570775200877823358449913875574180974604647065577793407421304631083373939 : Int) * 1099511627776 ≤ (1183242526568 : Int) * 44862583916725109297045297489084431296191502657411551679661124604592133285909500020272671658439571304579738920706843268870716121266934251520000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41478128076308251277731083548362042770269749365375654599982687666951825594997490774449579432777200899041142329720261909763233502615442343146455952353960013070336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogUp - q11EdgeS004G001082P03LogDown) / q11EdgeS004G001082P03LogDown)) + ((q11EdgeS004G001082P03LogK : Rat) * L2.hi))) = N3.frac (1183242526568) 1099511627776 := root129_rup_cert (1183242526568 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082P03LogPositive.lo = N3.frac (1183242526443) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082P03LogPositive.hi = N3.frac (147905315821) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1183242526443 : Int) * 1099511627776 = (1183242526443 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogK : Rat) * L2.lo))) = q11EdgeS004G001082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1183242526568 : Int) * 137438953472 = (147905315821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082P03LogY * q11EdgeS004G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P03LogY) * q11EdgeS004G001082P03LogP6) / ((1 : Rat) - (q11EdgeS004G001082P03LogY ^ 2))))) + ((q11EdgeS004G001082P03LogUp - q11EdgeS004G001082P03LogDown) / q11EdgeS004G001082P03LogDown)) + ((q11EdgeS004G001082P03LogK : Rat) * L2.hi))) = q11EdgeS004G001082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082P03LogValue : QI := ⟨((1183242526443 : Rat) / 1099511627776), ((147905315821 : Rat) / 137438953472)⟩
theorem q11EdgeS004G001082P03LogValue_exact : logI q11EdgeS004G001082P03LogArgument = q11EdgeS004G001082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P03LogArgument q11EdgeS004G001082P03LogK q11EdgeS004G001082P03LogPositive q11EdgeS004G001082P03LogValue q11EdgeS004G001082P03LogK_exact q11EdgeS004G001082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P03LogArgument = N3.frac (5225497505708748887310650478814554442764801) (1781395776199950043870594946193442876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1781395776199950043870594946193442876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1781395776199950043870594946193442876562499 rfl
  have hInt7 : (0 : Int) * 1781395776199950043870594946193442876562500 < (5225497505708748887310650478814554442764801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5225497505708748887310650478814554442764800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P03LogPositive.lo = N3.frac (1183242526443) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082P03LogPositive.hi = N3.frac (147905315821) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G001082P03LogValue.lo = N3.frac (1183242526443) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082P03LogValue.hi = N3.frac (147905315821) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1183242526443 : Int) * 1099511627776 = (1183242526443 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082P03LogPositive.lo = q11EdgeS004G001082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147905315821 : Int) * 137438953472 = (147905315821 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G001082P03LogPositive.hi = q11EdgeS004G001082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P03AtanMagnitude : Rat := ((720366260808797573717 : Rat) / 248361197162500000000)
def q11EdgeS004G001082P03AtanReduced : Rat := ((248361197162500000000 : Rat) / 720366260808797573717)
def q11EdgeS004G001082P03AtanRatio : Rat := ((273078527841202426283 : Rat) / 3129826240397690294868)
def q11EdgeS004G001082P03AtanDown : Rat := ((47966403499 : Rat) / 549755813888)
def q11EdgeS004G001082P03AtanUp : Rat := ((95932806999 : Rat) / 1099511627776)
def q11EdgeS004G001082P03AtanIndex : Nat := 1
theorem q11EdgeS004G001082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P03AtanArgument = q11EdgeS004G001082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P03AtanArgument = N3.frac (720366260808797573717) (248361197162500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (248361197162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248361197162499999999 rfl
  have hInt5 : (0 : Int) * 248361197162500000000 ≤ (720366260808797573717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720366260808797573717 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P03AtanMagnitude = N3.frac (720366260808797573717) (248361197162500000000) := rfl
  have hInt8 : (248361197162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (248361197162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (720366260808797573717 : Int) * 248361197162500000000 = (720366260808797573717 : Int) * 248361197162500000000 := rfl
  have hBridge11 : q11EdgeS004G001082P03AtanArgument = q11EdgeS004G001082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P03AtanMagnitude = q11EdgeS004G001082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P03AtanMagnitude = N3.frac (720366260808797573717) (248361197162500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (248361197162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248361197162499999999 rfl
  have hInt5 : (1 : Int) * 248361197162500000000 < (720366260808797573717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472005063646297573716 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (248361197162500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 248361197162500000000 * (720366260808797573717 : Int) = (248361197162500000000 : Int) * 1 * (720366260808797573717 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P03AtanMagnitude) = N3.frac (248361197162500000000) (720366260808797573717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P03AtanReduced = N3.frac (248361197162500000000) (720366260808797573717) := rfl
  have hInt14 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (248361197162500000000 : Int) * 720366260808797573717 = (248361197162500000000 : Int) * 720366260808797573717 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P03AtanMagnitude) = q11EdgeS004G001082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P03AtanIndex_exact : atIdx q11EdgeS004G001082P03AtanReduced = q11EdgeS004G001082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P03AtanReduced = N3.frac (248361197162500000000) (720366260808797573717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (720366260808797573717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720366260808797573716 rfl
  have hInt12 : (1 : Int) * 720366260808797573717 ≤ (248361197162500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266523316491202426283 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (720366260808797573717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720366260808797573716 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (248361197162500000000 : Int) * 8 < (3 : Int) * 720366260808797573717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174209205126392721150 rfl
  have hBridge25 : q11EdgeS004G001082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082P03AtanIndex]
theorem q11EdgeS004G001082P03AtanRatio_exact : (q11EdgeS004G001082P03AtanReduced - (q11EdgeS004G001082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P03AtanReduced * ((q11EdgeS004G001082P03AtanIndex : Rat) / 4)) = q11EdgeS004G001082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P03AtanReduced = N3.frac (248361197162500000000) (720366260808797573717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2881465043235190294868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((248361197162500000000 : Int) * 4 - (1 : Int) * 720366260808797573717) * (2881465043235190294868 : Int) = (273078527841202426283 : Int) * 720366260808797573717 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082P03AtanReduced - ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (273078527841202426283) (2881465043235190294868) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (248361197162500000000 : Int) * (1 : Int) * (720366260808797573717 : Int) = (62090299290625000000 : Int) * 720366260808797573717 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082P03AtanReduced * ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (62090299290625000000) (720366260808797573717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 720366260808797573717 + (62090299290625000000 : Int) * 1) * (720366260808797573717 : Int) = (782456560099422573717 : Int) * 1 * 720366260808797573717 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P03AtanReduced * ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (782456560099422573717) (720366260808797573717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2881465043235190294868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (720366260808797573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3129826240397690294868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (782456560099422573717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (273078527841202426283 : Int) * 720366260808797573717 * (3129826240397690294868 : Int) = (273078527841202426283 : Int) * 2881465043235190294868 * (782456560099422573717 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P03AtanReduced - ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P03AtanReduced * ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (273078527841202426283) (3129826240397690294868) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P03AtanRatio = N3.frac (273078527841202426283) (3129826240397690294868) := rfl
  have hInt35 : (3129826240397690294868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3129826240397690294868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (273078527841202426283 : Int) * 3129826240397690294868 = (273078527841202426283 : Int) * 3129826240397690294868 := rfl
  have hBridge38 : ((q11EdgeS004G001082P03AtanReduced - ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P03AtanReduced * ((q11EdgeS004G001082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P03AtanDown_exact : rdn q11EdgeS004G001082P03AtanRatio = q11EdgeS004G001082P03AtanDown := by
  have hBridge1 : q11EdgeS004G001082P03AtanRatio = N3.frac (273078527841202426283) (3129826240397690294868) := rfl
  have hInt2 : 0 < (3129826240397690294868 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95932806998 : Int) * 3129826240397690294868 ≤ (273078527841202426283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6641140992421350344 rfl
  have hInt4 : (273078527841202426283 : Int) * 1099511627776 < ((95932806998 : Int)+1) * 3129826240397690294868 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3123185099405268944523 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P03AtanRatio) = N3.frac (95932806998) 1099511627776 := root129_rdn_cert (95932806998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95932806998 : Int) * 549755813888 = (47966403499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P03AtanRatio) = q11EdgeS004G001082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P03AtanUp_exact : rup q11EdgeS004G001082P03AtanRatio = q11EdgeS004G001082P03AtanUp := by
  have hBridge1 : q11EdgeS004G001082P03AtanRatio = N3.frac (273078527841202426283) (3129826240397690294868) := rfl
  have hInt2 : 0 < (3129826240397690294868 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95932806999 : Int)-1) * 3129826240397690294868 < (273078527841202426283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6641140992421350343 rfl
  have hInt4 : (273078527841202426283 : Int) * 1099511627776 ≤ (95932806999 : Int) * 3129826240397690294868 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3123185099405268944524 rfl
  have hBridge5 : (rup q11EdgeS004G001082P03AtanRatio) = N3.frac (95932806999) 1099511627776 := root129_rup_cert (95932806999 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P03AtanUp = N3.frac (95932806999) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95932806999 : Int) * 1099511627776 = (95932806999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P03AtanRatio) = q11EdgeS004G001082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P03AtanH0 : Rat := ((1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371 : Rat) / (495 * 2 ^ 390))
def q11EdgeS004G001082P03AtanH1 : Rat := ((1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509 : Rat) / (495 * 2 ^ 312))
def q11EdgeS004G001082P03AtanH2 : Rat := ((2718317562157598831258458706310886462975338558763260529645804402566216331 : Rat) / (495 * 2 ^ 234))
def q11EdgeS004G001082P03AtanH3 : Rat := ((8989831629421456623991741998545171661341821949839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G001082P03AtanH4 : Rat := ((3303839021158570315454975 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G001082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P03AtanP1 : Rat := ((2300775864628879443001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G001082P03AtanP2 : Rat := ((5293569579258767784040418409557248007886001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G001082P03AtanP3 : Rat := ((12179317125692225016392250883643524529479541186501629164385329001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G001082P03AtanP4 : Rat := ((28021878890453847780310161964584810447556874611236445443888436569877734632685011772001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G001082P03AtanP5 : Rat := ((64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G001082P03AtanP6 : Rat := ((148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G001082P03AtanH6_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 6 0 = q11EdgeS004G001082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P03AtanH5_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 5 1 = q11EdgeS004G001082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2300775864628879443001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH6)) = q11EdgeS004G001082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P03AtanDown ^ 2) 5 0 q11EdgeS004G001082P03AtanH6 q11EdgeS004G001082P03AtanH5 q11EdgeS004G001082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c059d3b33e157ed : q11EdgeS004G001082P03AtanH4 = N3.frac (3303839021158570315454975) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanH4_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 4 2 = q11EdgeS004G001082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH4 = N3.frac (3303839021158570315454975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c059d3b33e157ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2300775864628879443001 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2300775864628879443001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH5) = N3.frac (-2300775864628879443001) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2300775864628879443001 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303839021158570315454975 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH5)) = N3.frac (3303839021158570315454975) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303839021158570315454975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303839021158570315454975 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH5)) = q11EdgeS004G001082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P03AtanDown ^ 2) 4 1 q11EdgeS004G001082P03AtanH5 q11EdgeS004G001082P03AtanH4 q11EdgeS004G001082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_31f225dcf5b1020a : q11EdgeS004G001082P03AtanH3 = N3.frac (8989831629421456623991741998545171661341821949839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanH3_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 3 3 = q11EdgeS004G001082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH3 = N3.frac (8989831629421456623991741998545171661341821949839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31f225dcf5b1020a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P03AtanH4 = N3.frac (3303839021158570315454975) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c059d3b33e157ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2300775864628879443001 : Int) * (3303839021158570315454975 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7601393080500740341936843412404217539894379975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH4) = N3.frac (-7601393080500740341936843412404217539894379975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7601393080500740341936843412404217539894379975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8989831629421456623991741998545171661341821949839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH4)) = N3.frac (8989831629421456623991741998545171661341821949839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8989831629421456623991741998545171661341821949839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8989831629421456623991741998545171661341821949839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH4)) = q11EdgeS004G001082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P03AtanDown ^ 2) 3 2 q11EdgeS004G001082P03AtanH4 q11EdgeS004G001082P03AtanH3 q11EdgeS004G001082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39fada1bc0a5f0b8 : q11EdgeS004G001082P03AtanH2 = N3.frac (2718317562157598831258458706310886462975338558763260529645804402566216331) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanH2_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 2 4 = q11EdgeS004G001082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH2 = N3.frac (2718317562157598831258458706310886462975338558763260529645804402566216331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39fada1bc0a5f0b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P03AtanH3 = N3.frac (8989831629421456623991741998545171661341821949839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_31f225dcf5b1020a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2300775864628879443001 : Int) * (8989831629421456623991741998545171661341821949839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2954798234292885713140923030163123239060118843242509239711038011660977 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH3) = N3.frac (-2954798234292885713140923030163123239060118843242509239711038011660977) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2954798234292885713140923030163123239060118843242509239711038011660977 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2718317562157598831258458706310886462975338558763260529645804402566216331 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH3)) = N3.frac (2718317562157598831258458706310886462975338558763260529645804402566216331) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2718317562157598831258458706310886462975338558763260529645804402566216331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2718317562157598831258458706310886462975338558763260529645804402566216331 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH3)) = q11EdgeS004G001082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P03AtanDown ^ 2) 2 3 q11EdgeS004G001082P03AtanH3 q11EdgeS004G001082P03AtanH2 q11EdgeS004G001082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4d5364802792f90 : q11EdgeS004G001082P03AtanH1 = N3.frac (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanH1_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 1 5 = q11EdgeS004G001082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH1 = N3.frac (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4d5364802792f90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P03AtanH2 = N3.frac (2718317562157598831258458706310886462975338558763260529645804402566216331) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39fada1bc0a5f0b8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2300775864628879443001 : Int) * (2718317562157598831258458706310886462975338558763260529645804402566216331 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-6254239439409017189543577486102180153552537905609537438587360627595591916669870685259349849331 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH2) = N3.frac (-6254239439409017189543577486102180153552537905609537438587360627595591916669870685259349849331) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-6254239439409017189543577486102180153552537905609537438587360627595591916669870685259349849331 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH2)) = N3.frac (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH2)) = q11EdgeS004G001082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P03AtanDown ^ 2) 1 4 q11EdgeS004G001082P03AtanH2 q11EdgeS004G001082P03AtanH1 q11EdgeS004G001082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24a54ed478259000 : q11EdgeS004G001082P03AtanH0 = N3.frac (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanH0_exact : hsum (-q11EdgeS004G001082P03AtanDown ^ 2) 0 6 = q11EdgeS004G001082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge8 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (-2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P03AtanH0 = N3.frac (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_24a54ed478259000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P03AtanH1 = N3.frac (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4d5364802792f90
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2300775864628879443001 : Int) * (1370456154806490059354122756568491956211471861269576818191341800664069465715383608821727932746509 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-3153112444510871622409890764672397904693271273853018047070151562873343074579758478191311216350636669710763768047233509 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH1) = N3.frac (-3153112444510871622409890764672397904693271273853018047070151562873343074579758478191311216350636669710763768047233509) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-3153112444510871622409890764672397904693271273853018047070151562873343074579758478191311216350636669710763768047233509 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH1)) = N3.frac (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P03AtanDown ^ 2)) * q11EdgeS004G001082P03AtanH1)) = q11EdgeS004G001082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P03AtanDown ^ 2) 0 5 q11EdgeS004G001082P03AtanH1 q11EdgeS004G001082P03AtanH0 q11EdgeS004G001082P03AtanH1_exact hBridge33
theorem q11EdgeS004G001082P03AtanP0_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20778a2ece18f548 : q11EdgeS004G001082P03AtanP1 = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanP1_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP1 = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_20778a2ece18f548
  have hBridge2 : q11EdgeS004G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge10 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2300775864628879443001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03AtanP0 * (q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2300775864628879443001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2300775864628879443001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P03AtanP0 * (q11EdgeS004G001082P03AtanDown ^ 2)) = q11EdgeS004G001082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03AtanDown ^ 2) 0 q11EdgeS004G001082P03AtanP0 q11EdgeS004G001082P03AtanP1 q11EdgeS004G001082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d7394e6cb36e1b78 : q11EdgeS004G001082P03AtanP2 = N3.frac (5293569579258767784040418409557248007886001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanP2_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP2 = N3.frac (5293569579258767784040418409557248007886001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7394e6cb36e1b78
  have hBridge2 : q11EdgeS004G001082P03AtanP1 = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_20778a2ece18f548
  have hBridge3 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge10 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2300775864628879443001 : Int) * (2300775864628879443001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5293569579258767784040418409557248007886001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03AtanP1 * (q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (5293569579258767784040418409557248007886001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5293569579258767784040418409557248007886001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5293569579258767784040418409557248007886001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P03AtanP1 * (q11EdgeS004G001082P03AtanDown ^ 2)) = q11EdgeS004G001082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03AtanDown ^ 2) 1 q11EdgeS004G001082P03AtanP1 q11EdgeS004G001082P03AtanP2 q11EdgeS004G001082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a199ea5380ecba65 : q11EdgeS004G001082P03AtanP3 = N3.frac (12179317125692225016392250883643524529479541186501629164385329001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanP3_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP3 = N3.frac (12179317125692225016392250883643524529479541186501629164385329001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a199ea5380ecba65
  have hBridge2 : q11EdgeS004G001082P03AtanP2 = N3.frac (5293569579258767784040418409557248007886001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7394e6cb36e1b78
  have hBridge3 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge10 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5293569579258767784040418409557248007886001 : Int) * (2300775864628879443001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12179317125692225016392250883643524529479541186501629164385329001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03AtanP2 * (q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (12179317125692225016392250883643524529479541186501629164385329001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12179317125692225016392250883643524529479541186501629164385329001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12179317125692225016392250883643524529479541186501629164385329001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P03AtanP2 * (q11EdgeS004G001082P03AtanDown ^ 2)) = q11EdgeS004G001082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03AtanDown ^ 2) 2 q11EdgeS004G001082P03AtanP2 q11EdgeS004G001082P03AtanP3 q11EdgeS004G001082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cba9619fabc19133 : q11EdgeS004G001082P03AtanP4 = N3.frac (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanP4_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP4 = N3.frac (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cba9619fabc19133
  have hBridge2 : q11EdgeS004G001082P03AtanP3 = N3.frac (12179317125692225016392250883643524529479541186501629164385329001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a199ea5380ecba65
  have hBridge3 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge10 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12179317125692225016392250883643524529479541186501629164385329001 : Int) * (2300775864628879443001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03AtanP3 * (q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P03AtanP3 * (q11EdgeS004G001082P03AtanDown ^ 2)) = q11EdgeS004G001082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03AtanDown ^ 2) 3 q11EdgeS004G001082P03AtanP3 q11EdgeS004G001082P03AtanP4 q11EdgeS004G001082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb3d5f0e87b2b16b : q11EdgeS004G001082P03AtanP5 = N3.frac (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanP5_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP5 = N3.frac (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb3d5f0e87b2b16b
  have hBridge2 : q11EdgeS004G001082P03AtanP4 = N3.frac (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cba9619fabc19133
  have hBridge3 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge10 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28021878890453847780310161964584810447556874611236445443888436569877734632685011772001 : Int) * (2300775864628879443001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03AtanP4 * (q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P03AtanP4 * (q11EdgeS004G001082P03AtanDown ^ 2)) = q11EdgeS004G001082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03AtanDown ^ 2) 4 q11EdgeS004G001082P03AtanP4 q11EdgeS004G001082P03AtanP5 q11EdgeS004G001082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6adee91361bbe5b5 : q11EdgeS004G001082P03AtanP6 = N3.frac (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanP6_exact : (q11EdgeS004G001082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P03AtanP6 = N3.frac (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6adee91361bbe5b5
  have hBridge2 : q11EdgeS004G001082P03AtanP5 = N3.frac (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb3d5f0e87b2b16b
  have hBridge3 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47966403499 : Int) * (47966403499 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2300775864628879443001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P03AtanDown ^ 2) = (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanDown) := pow_two q11EdgeS004G001082P03AtanDown
  have hBridge10 : (q11EdgeS004G001082P03AtanDown ^ 2) = N3.frac (2300775864628879443001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64472062632709696567337690770226249530062086355291929701234055395333325463528009370050409316121116887215001 : Int) * (2300775864628879443001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P03AtanP5 * (q11EdgeS004G001082P03AtanDown ^ 2)) = N3.frac (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P03AtanP5 * (q11EdgeS004G001082P03AtanDown ^ 2)) = q11EdgeS004G001082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P03AtanDown ^ 2) 5 q11EdgeS004G001082P03AtanP5 q11EdgeS004G001082P03AtanP6 q11EdgeS004G001082P03AtanP5_exact hBridge19
def q11EdgeS004G001082P03AtanSeries : QI := ⟨((234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283 : Rat) / (6435 * 2 ^ 507)), ((234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS004G001082P03AtanShifted : QI := ⟨((85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971 : Rat) / (613689422607421875 * 2 ^ 507)), ((85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G001082P03AtanPositive : QI := ⟨((318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883 : Rat) / (613689422607421875 * 2 ^ 507)), ((318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS004G001082P03AtanValue : QI := ⟨((681030729119 : Rat) / 549755813888), ((21282210285 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_e09067d4b6b386c3 : q11EdgeS004G001082P03AtanSeries.lo = N3.frac (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_311f655ea1dba3e4 : q11EdgeS004G001082P03AtanSeries.hi = N3.frac (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanSeries_exact : atser q11EdgeS004G001082P03AtanRatio = q11EdgeS004G001082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P03AtanRatio q11EdgeS004G001082P03AtanDown q11EdgeS004G001082P03AtanUp q11EdgeS004G001082P03AtanH0 q11EdgeS004G001082P03AtanP6 q11EdgeS004G001082P03AtanSeries
    q11EdgeS004G001082P03AtanDown_exact q11EdgeS004G001082P03AtanUp_exact q11EdgeS004G001082P03AtanH0_exact q11EdgeS004G001082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P03AtanDown = N3.frac (47966403499) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082P03AtanUp = N3.frac (95932806999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P03AtanH0 = N3.frac (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_24a54ed478259000
  have hBridge7 : q11EdgeS004G001082P03AtanP6 = N3.frac (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6adee91361bbe5b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47966403499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47966403499 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (47966403499 : Int) * (1245102443857266229822590099607877287440232868814492332393531783483631122646451873691412643738403490831043210964872697371 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (59723086219648625942736823903074043648235814632078272994429773984256954290534067294166881480866597643271965492245664917265902501129 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanH0) = N3.frac (59723086219648625942736823903074043648235814632078272994429773984256954290534067294166881480866597643271965492245664917265902501129) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47966403499 : Int) * (148335765648179921618478269282231173399061653186954083402647996607684414560691456818814370890851822136841393797421648767011658001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) = N3.frac (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) / (13 : Rat)) = N3.frac (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((59723086219648625942736823903074043648235814632078272994429773984256954290534067294166881480866597643271965492245664917265902501129 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanH0) - ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) / (13 : Rat))) = N3.frac (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((59723086219648625942736823903074043648235814632078272994429773984256954290534067294166881480866597643271965492245664917265902501129 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7115133188413701395302121798754677574255626604743438847277112690348173832871717242213385048930438588435114688252682670596337028112957745499 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (234652538113516132654370881002173163972488299731385947297404149865403281339163659312276541077141565265782527998570865473882452243318383272252672145854658293 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanH0) + ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) / (13 : Rat))) = N3.frac (234652538113516132654370881002173163972488299731385947297404149865403281339163659312276541077141565265782527998570865473882452243318383272252672145854658293) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95932806999 : Int) * 549755813888 - (47966403499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G001082P03AtanUp - q11EdgeS004G001082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((234652538113516132654370881002173163972488299731385947297404149865403281339163659312276541077141565265782527998570865473882452243318383272252672145854658293 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanH0) + ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P03AtanUp - q11EdgeS004G001082P03AtanDown)) = N3.frac (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082P03AtanSeries.lo = N3.frac (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e09067d4b6b386c3
  have hBridge52 : q11EdgeS004G001082P03AtanSeries.hi = N3.frac (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_311f655ea1dba3e4
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanH0) - ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) / (13 : Rat))) = q11EdgeS004G001082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanH0) + ((q11EdgeS004G001082P03AtanDown * q11EdgeS004G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P03AtanUp - q11EdgeS004G001082P03AtanDown)) = q11EdgeS004G001082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fd6a54a986de283d : q11EdgeS004G001082P03AtanShifted.lo = N3.frac (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15bf63cf1d2809d4 : q11EdgeS004G001082P03AtanShifted.hi = N3.frac (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanShifted_exact : atanS q11EdgeS004G001082P03AtanReduced = q11EdgeS004G001082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P03AtanReduced q11EdgeS004G001082P03AtanRatio q11EdgeS004G001082P03AtanIndex q11EdgeS004G001082P03AtanSeries q11EdgeS004G001082P03AtanShifted
    q11EdgeS004G001082P03AtanIndex_exact q11EdgeS004G001082P03AtanRatio_exact q11EdgeS004G001082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P03AtanSeries.lo = N3.frac (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e09067d4b6b386c3
  have hBridge9 : q11EdgeS004G001082P03AtanSeries.hi = N3.frac (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_311f655ea1dba3e4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (234652538113509088672514351437791814871907532600587434227065453860944476997600214620181998077071774014584086864368314710341082087474492898594840317686614283 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082P03AtanSeries.lo) = N3.frac (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (234652538115968336258043172263030168144084860421997791663621079718403607881545161648617506868825423880676762719568605500953527880321826597874769327976969973 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082P03AtanSeries.hi) = N3.frac (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P03AtanShifted.lo = N3.frac (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd6a54a986de283d
  have hBridge21 : q11EdgeS004G001082P03AtanShifted.hi = N3.frac (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15bf63cf1d2809d4
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082P03AtanSeries.lo) = q11EdgeS004G001082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082P03AtanSeries.hi) = q11EdgeS004G001082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_540ca05b7c47c0db : q11EdgeS004G001082P03AtanPositive.lo = N3.frac (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_538332ccf4afb79c : q11EdgeS004G001082P03AtanPositive.hi = N3.frac (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P03AtanPositive_exact : atanP q11EdgeS004G001082P03AtanMagnitude = q11EdgeS004G001082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P03AtanMagnitude q11EdgeS004G001082P03AtanReduced q11EdgeS004G001082P03AtanShifted q11EdgeS004G001082P03AtanPositive
    q11EdgeS004G001082P03AtanReduced_exact q11EdgeS004G001082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P03AtanMagnitude = N3.frac (720366260808797573717) (248361197162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (248361197162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248361197162499999999 rfl
  have hInt7 : (1 : Int) * 248361197162500000000 < (720366260808797573717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472005063646297573716 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P03AtanShifted.lo = N3.frac (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd6a54a986de283d
  have hBridge24 : q11EdgeS004G001082P03AtanShifted.hi = N3.frac (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15bf63cf1d2809d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (85370108716416744805356949703746768286957016197730307762600688182492205324644839299003820942618313746991030388533031553320877461890986109450034107661101883629751289942757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P03AtanShifted.hi) = N3.frac (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (85370108716182212678842393431520230435321821800721767496949821359445651322307560752042765591113143445474957192646963947068538052939063591877853059264630340212742767602971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P03AtanShifted.lo) = N3.frac (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P03AtanPositive.lo = N3.frac (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_540ca05b7c47c0db
  have hBridge46 : q11EdgeS004G001082P03AtanPositive.hi = N3.frac (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_538332ccf4afb79c
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P03AtanShifted.hi) = q11EdgeS004G001082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P03AtanShifted.lo) = q11EdgeS004G001082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P03AtanValue_exact : atanI q11EdgeS004G001082P03AtanArgument = q11EdgeS004G001082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P03AtanArgument q11EdgeS004G001082P03AtanMagnitude q11EdgeS004G001082P03AtanPositive q11EdgeS004G001082P03AtanValue
    q11EdgeS004G001082P03AtanMagnitude_exact q11EdgeS004G001082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P03AtanArgument = N3.frac (720366260808797573717) (248361197162500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (248361197162500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248361197162499999999 rfl
  have hInt7 : (0 : Int) * 248361197162500000000 ≤ (720366260808797573717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720366260808797573717 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P03AtanPositive.lo = N3.frac (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_540ca05b7c47c0db
  have hBridge10 : q11EdgeS004G001082P03AtanPositive.hi = N3.frac (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_538332ccf4afb79c
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1362061458238 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136917389237719778875596970086779614251465010257271525871633685662166419748201209621919960209265638659992049485806437650993951217732466245788684407038707423147272551006208 rfl
  have hInt13 : (318532182342115916501370321289999717080813505808616067758600873038779717704524762622881745946679386997405538145190690098643220184937489326639247630247222337622427137305883 : Int) * 1099511627776 < ((1362061458238 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120214795354707869238842430536823908020435521557756817882333354788256199634905244976149412887868068020500575176801583063658307643019151238319824809729292576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P03AtanPositive.lo) = N3.frac (1362061458238) 1099511627776 := root129_rdn_cert (1362061458238 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1362061458240 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 137656006248677801169403935048539679311459862201789339836486437651600559615655834961381571265239773420758847174216811922837504064401756627564487801454048891136250147241983 rfl
  have hInt17 : (318532182342350448629170538485188393173020897208742625635611242520901413425631876372094914395100089571911958206562426238298022717202451947784689972947451968459978205729509 : Int) * 1099511627776 ≤ (1362061458240 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119476178343749846945035465575063842960440669613239003917480602798822059767450619636687801831893933259733777488391208791814754796349860856544021415313951108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS004G001082P03AtanPositive.hi) = N3.frac (1362061458240) 1099511627776 := root129_rup_cert (1362061458240 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P03AtanValue.lo = N3.frac (681030729119) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G001082P03AtanValue.hi = N3.frac (21282210285) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1362061458238 : Int) * 549755813888 = (681030729119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P03AtanPositive.lo) = q11EdgeS004G001082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1362061458240 : Int) * 17179869184 = (21282210285 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P03AtanPositive.hi) = q11EdgeS004G001082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P03 : EV := ⟨⟨((-62000646547 : Rat) / 1099511627776), ((-15500161611 : Rat) / 274877906944)⟩, ⟨((1183242526443 : Rat) / 2199023255552), ((147905315821 : Rat) / 274877906944)⟩, ⟨((681030729119 : Rat) / 549755813888), ((21282210285 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G001082P03AtU_exact : edge q11EdgeS004G001082P03U q11EdgeS004G001082Y = q11EdgeS004G001082P03 := by
  refine q11Edge082_exact q11EdgeS004G001082P03U q11EdgeS004G001082Y q11EdgeS004G001082P03LogArgument q11EdgeS004G001082P03AtanArgument q11EdgeS004G001082P03LogValue q11EdgeS004G001082P03AtanValue q11EdgeS004G001082P03
    q11EdgeS004G001082P03LogArgument_exact q11EdgeS004G001082P03AtanArgument_exact q11EdgeS004G001082P03LogValue_exact q11EdgeS004G001082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P03U = N3.frac (2161098782426392721151) (1334689393154808151250) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (1334689393154808151250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1334689393154808151249 rfl
  have hInt18 : (0 : Int) * 1334689393154808151250 ≤ (2161098782426392721151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161098782426392721151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P03LogValue.lo = N3.frac (1183242526443) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082P03LogValue.hi = N3.frac (147905315821) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1183242526443 : Int) * (2199023255552 : Int) = (1183242526443 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) = N3.frac (1183242526443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (147905315821 : Int) * (274877906944 : Int) = (147905315821 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) = N3.frac (147905315821) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P03AtanValue.lo = N3.frac (681030729119) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G001082P03AtanValue.hi = N3.frac (21282210285) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1183242526443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1015780729109 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1015780729109) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2161098782426392721151 : Int) * (-1015780729109 : Int) * (2935013014486009484683761418240000 : Int) = (-2195202496889653354415533305684459 : Int) * 1334689393154808151250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2195202496889653354415533305684459) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (681030729119 : Int) * (4585957835134389819818377216 : Int) = (3171405134783345417340703125 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.lo) = N3.frac (3171405134783345417340703125) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2195202496889653354415533305684459 : Int) * 4585957835134389819818377216 + (3171405134783345417340703125 : Int) * 2935013014486009484683761418240000) * (2935013014486009484683761418240000 : Int) = (-165503210628312287317483305684459 : Int) * 2935013014486009484683761418240000 * 4585957835134389819818377216 := rfl
  have hBridge57 : ((q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.lo)) = N3.frac (-165503210628312287317483305684459) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((147905315821 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-126972591123 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) - (1 : Rat)) = N3.frac (-126972591123) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1334689393154808151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (366876626810751185585470177280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2161098782426392721151 : Int) * (-126972591123 : Int) * (366876626810751185585470177280000 : Int) = (-274400312077439500826529276942573 : Int) * 1334689393154808151250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) - (1 : Rat))) = N3.frac (-274400312077439500826529276942573) (366876626810751185585470177280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (143311182347949681869324288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (21282210285 : Int) * (143311182347949681869324288 : Int) = (99106410462125068430859375 : Int) * 1067751514523846521 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.hi) = N3.frac (99106410462125068430859375) (143311182347949681869324288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (366876626810751185585470177280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (143311182347949681869324288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (366876626810751185585470177280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-274400312077439500826529276942573 : Int) * 143311182347949681869324288 + (99106410462125068430859375 : Int) * 366876626810751185585470177280000) * (366876626810751185585470177280000 : Int) = (-20687901294399325643529276942573 : Int) * 366876626810751185585470177280000 * 143311182347949681869324288 := rfl
  have hBridge77 : ((q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.hi)) = N3.frac (-20687901294399325643529276942573) (366876626810751185585470177280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2935013014486009484683761418240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-62000646547 : Int) * 2935013014486009484683761418240000 ≤ (-165503210628312287317483305684459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1902238196259631825948769901346816 rfl
  have hInt80 : (-165503210628312287317483305684459 : Int) * 1099511627776 < ((-62000646547 : Int)+1) * 2935013014486009484683761418240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032774818226377658734991516893183 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.lo))) = N3.frac (-62000646547) 1099511627776 := root129_rdn_cert (-62000646547 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (366876626810751185585470177280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-62000646444 : Int)-1) * 366876626810751185585470177280000 < (-20687901294399325643529276942573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353372251875742777988008065892351 rfl
  have hInt84 : (-20687901294399325643529276942573 : Int) * 1099511627776 ≤ (-62000646444 : Int) * 366876626810751185585470177280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13504374935008407597462111387648 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.hi))) = N3.frac (-62000646444) 1099511627776 := root129_rup_cert (-62000646444 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P03.g.lo = N3.frac (-62000646547) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-62000646547 : Int) * 1099511627776 = (-62000646547 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.lo))) = q11EdgeS004G001082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P03.g.hi = N3.frac (-15500161611) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-62000646444 : Int) * 274877906944 = (-15500161611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P03AtanValue.hi))) = q11EdgeS004G001082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P03.l.lo = N3.frac (1183242526443) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1183242526443 : Int) * 2199023255552 = (1183242526443 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.lo) = q11EdgeS004G001082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P03.l.hi = N3.frac (147905315821) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (147905315821 : Int) * 274877906944 = (147905315821 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P03LogValue.hi) = q11EdgeS004G001082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P03.a.lo = N3.frac (681030729119) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (681030729119 : Int) * 549755813888 = (681030729119 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G001082P03AtanValue.lo = q11EdgeS004G001082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P03.a.hi = N3.frac (21282210285) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (21282210285 : Int) * 17179869184 = (21282210285 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G001082P03AtanValue.hi = q11EdgeS004G001082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P03_exact : edge (q11EdgeS004G001082X - pinnedEdge 3) q11EdgeS004G001082Y = q11EdgeS004G001082P03 := by
  rw [q11EdgeS004G001082P03U_exact]
  exact q11EdgeS004G001082P03AtU_exact

end Li2Lean.P0.Q11Data
end
