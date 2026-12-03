/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082F02U : Rat := ((26312350430733573295789 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082F02LogArgument : Rat := ((712206019962493010002321052458834735685132521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082F02AtanArgument : Rat := ((26312350430733573295789 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082F02U_exact : q11EdgeS004G020082X + frequencyEdge 2 = q11EdgeS004G020082F02U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 2 + (5 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (26312350430733573295789 : Int) * 5757660409708729805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G020082X + frequencyEdge 2) = N3.frac (26312350430733573295789) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082F02U = N3.frac (26312350430733573295789) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26312350430733573295789 : Int) * 5757660409708729805000 = (26312350430733573295789 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X + frequencyEdge 2) = q11EdgeS004G020082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082F02LogArgument_exact : q11EdgeS004G020082F02U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082F02LogArgument := by
  have hBridge1 : q11EdgeS004G020082F02U = N3.frac (26312350430733573295789) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26312350430733573295789 : Int) * (26312350430733573295789 : Int) * (33150653393527298359355878426495338025000000 : Int) = (692339785189725260150318552458834735685132521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082F02U * q11EdgeS004G020082F02U) = N3.frac (692339785189725260150318552458834735685132521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02U ^ 2) = (q11EdgeS004G020082F02U * q11EdgeS004G020082F02U) := pow_two q11EdgeS004G020082F02U
  have hBridge8 : (q11EdgeS004G020082F02U ^ 2) = N3.frac (692339785189725260150318552458834735685132521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((692339785189725260150318552458834735685132521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (712206019962493010002321052458834735685132521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082F02U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (712206019962493010002321052458834735685132521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082F02LogArgument = N3.frac (712206019962493010002321052458834735685132521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (712206019962493010002321052458834735685132521 : Int) * 33150653393527298359355878426495338025000000 = (712206019962493010002321052458834735685132521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082F02U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082F02AtanArgument_exact : q11EdgeS004G020082F02U / q11EdgeS004G020082Y = q11EdgeS004G020082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G020082F02U = N3.frac (26312350430733573295789) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26312350430733573295789 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (26312350430733573295789 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082F02U / q11EdgeS004G020082Y) = N3.frac (26312350430733573295789) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082F02AtanArgument = N3.frac (26312350430733573295789) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26312350430733573295789 : Int) * 4457155457550000000000 = (26312350430733573295789 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082F02U / q11EdgeS004G020082Y) = q11EdgeS004G020082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082F02LogK : Int := 5
def q11EdgeS004G020082F02LogDown : Rat := ((738181906085 : Rat) / 1099511627776)
def q11EdgeS004G020082F02LogUp : Rat := ((369090953043 : Rat) / 549755813888)
def q11EdgeS004G020082F02LogY : Rat := ((-361329721691 : Rat) / 1837693533861)
theorem q11EdgeS004G020082F02LogK_exact : logRed q11EdgeS004G020082F02LogArgument = q11EdgeS004G020082F02LogK := by
  have hBridge1 : q11EdgeS004G020082F02LogArgument = N3.frac (712206019962493010002321052458834735685132521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13578666054459050421717829505987488961630119 : Int) * 712206019962493010002321052458834735685132521 + (291722989355447350964104084132609398199255868 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082F02LogArgument.num = (712206019962493010002321052458834735685132521 : Int) ∧ q11EdgeS004G020082F02LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-13578666054459050421717829505987488961630119) (291722989355447350964104084132609398199255868) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 712206019962493010002321052458834735685132521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (712206019962493010002321052458834735685132521 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 712206019962493010002321052458834735685132521 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530410454296436773749694054823925408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (712206019962493010002321052458834735685132521 : Int) * 1 * (530410454296436773749694054823925408400000000 : Int) = (712206019962493010002321052458834735685132521 : Int) * 33150653393527298359355878426495338025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082F02LogArgument / pow2z (4 : Int)) = N3.frac (712206019962493010002321052458834735685132521) (530410454296436773749694054823925408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (530410454296436773749694054823925408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530410454296436773749694054823925408399999999 rfl
  have hInt41 : (4 : Int) * 530410454296436773749694054823925408400000000 < (712206019962493010002321052458834735685132521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14976242701731935008186938080802573455397562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G020082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G020082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 712206019962493010002321052458834735685132521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G020082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G020082F02LogDown_exact : rdn (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK) = q11EdgeS004G020082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogArgument = N3.frac (712206019962493010002321052458834735685132521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1060820908592873547499388109647850816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (712206019962493010002321052458834735685132521 : Int) * 1 * (1060820908592873547499388109647850816800000000 : Int) = (712206019962493010002321052458834735685132521 : Int) * 33150653393527298359355878426495338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK) = N3.frac (712206019962493010002321052458834735685132521) (1060820908592873547499388109647850816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1060820908592873547499388109647850816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (738181906085 : Int) * 1060820908592873547499388109647850816800000000 ≤ (712206019962493010002321052458834735685132521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 918089354199769776131373396182632538984503296 rfl
  have hInt18 : (712206019962493010002321052458834735685132521 : Int) * 1099511627776 < ((738181906085 : Int)+1) * 1060820908592873547499388109647850816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142731554393103771368014713465218277815496703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK)) = N3.frac (738181906085) 1099511627776 := root129_rdn_cert (738181906085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F02LogDown = N3.frac (738181906085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738181906085 : Int) * 1099511627776 = (738181906085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK)) = q11EdgeS004G020082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F02LogUp_exact : rup (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK) = q11EdgeS004G020082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G020082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogArgument = N3.frac (712206019962493010002321052458834735685132521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1060820908592873547499388109647850816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (712206019962493010002321052458834735685132521 : Int) * 1 * (1060820908592873547499388109647850816800000000 : Int) = (712206019962493010002321052458834735685132521 : Int) * 33150653393527298359355878426495338025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK) = N3.frac (712206019962493010002321052458834735685132521) (1060820908592873547499388109647850816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1060820908592873547499388109647850816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((738181906086 : Int)-1) * 1060820908592873547499388109647850816800000000 < (712206019962493010002321052458834735685132521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918089354199769776131373396182632538984503295 rfl
  have hInt18 : (712206019962493010002321052458834735685132521 : Int) * 1099511627776 ≤ (738181906086 : Int) * 1060820908592873547499388109647850816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142731554393103771368014713465218277815496704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK)) = N3.frac (738181906086) 1099511627776 := root129_rup_cert (738181906086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F02LogUp = N3.frac (369090953043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738181906086 : Int) * 549755813888 = (369090953043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082F02LogArgument / pow2z q11EdgeS004G020082F02LogK)) = q11EdgeS004G020082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F02LogY_exact : logCoordinate q11EdgeS004G020082F02LogDown = q11EdgeS004G020082F02LogY := by
  have hBridge1 : q11EdgeS004G020082F02LogDown = N3.frac (738181906085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738181906085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-361329721691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082F02LogDown - (1 : Rat)) = N3.frac (-361329721691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((738181906085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1837693533861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082F02LogDown + (1 : Rat)) = N3.frac (1837693533861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-361329721691 : Int) * 1099511627776 * (1837693533861 : Int) = (-361329721691 : Int) * 1099511627776 * (1837693533861 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082F02LogDown - (1 : Rat)) / (q11EdgeS004G020082F02LogDown + (1 : Rat))) = N3.frac (-361329721691) (1837693533861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082F02LogDown = ((q11EdgeS004G020082F02LogDown - (1 : Rat)) / (q11EdgeS004G020082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082F02LogDown = N3.frac (-361329721691) (1837693533861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt23 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-361329721691 : Int) * 1837693533861 = (-361329721691 : Int) * 1837693533861 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082F02LogDown = q11EdgeS004G020082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082F02LogH0 : Rat := ((171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052 : Rat) / 169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385)
def q11EdgeS004G020082F02LogH1 : Rat := ((17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307 : Rat) / 50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185)
def q11EdgeS004G020082F02LogH2 : Rat := ((3050150226743726726047449435867106329014953244984196636957509084985526873952 : Rat) / 14828569356754399128691994791246122011426671078271459436376381629923249606985)
def q11EdgeS004G020082F02LogH3 : Rat := ((129345731640808667664614458919914991673369519378631 : Rat) / 878179053565093381464431185467531975494506892012157)
def q11EdgeS004G020082F02LogH4 : Rat := ((4258147253148388170259540 : Rat) / 37148292768339833889240531)
def q11EdgeS004G020082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F02LogP1 : Rat := ((130559167777295515899481 : Rat) / 3377117524394530353567321)
def q11EdgeS004G020082F02LogP2 : Rat := ((17045696290699999741531309222094320064496069361 : Rat) / 11404922773572641317719885525552363318110479117041)
def q11EdgeS004G020082F02LogP3 : Rat := ((2225471921898325105300068991304624780976370534052308842367204879901641 : Rat) / 38515764562998439295303882574665251977731613190315479055523069168631817161)
def q11EdgeS004G020082F02LogP4 : Rat := ((290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321 : Rat) / 130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681)
def q11EdgeS004G020082F02LogP5 : Rat := ((37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401 : Rat) / 439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601)
def q11EdgeS004G020082F02LogP6 : Rat := ((4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881 : Rat) / 1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921)
theorem q11EdgeS004G020082F02LogH6_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 6 0 = q11EdgeS004G020082F02LogH6 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082F02LogH5_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 5 1 = q11EdgeS004G020082F02LogH5 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130559167777295515899481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3377117524394530353567321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH6)) = q11EdgeS004G020082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 5 0 q11EdgeS004G020082F02LogH6 q11EdgeS004G020082F02LogH5 q11EdgeS004G020082F02LogH6_exact hBridge32
theorem q11EdgeS004G020082F02LogH4_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 4 2 = q11EdgeS004G020082F02LogH4 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH4 = N3.frac (4258147253148388170259540) (37148292768339833889240531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37148292768339833889240531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130559167777295515899481 : Int) * (1 : Int) * (37148292768339833889240531 : Int) = (130559167777295515899481 : Int) * 3377117524394530353567321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH5) = N3.frac (130559167777295515899481) (37148292768339833889240531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37148292768339833889240531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37148292768339833889240531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37148292768339833889240531 + (130559167777295515899481 : Int) * 9) * (37148292768339833889240531 : Int) = (4258147253148388170259540 : Int) * 9 * 37148292768339833889240531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH5)) = N3.frac (4258147253148388170259540) (37148292768339833889240531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37148292768339833889240531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37148292768339833889240531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4258147253148388170259540 : Int) * 37148292768339833889240531 = (4258147253148388170259540 : Int) * 37148292768339833889240531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH5)) = q11EdgeS004G020082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 4 1 q11EdgeS004G020082F02LogH5 q11EdgeS004G020082F02LogH4 q11EdgeS004G020082F02LogH5_exact hBridge32
theorem q11EdgeS004G020082F02LogH3_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 3 3 = q11EdgeS004G020082F02LogH3 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH3 = N3.frac (129345731640808667664614458919914991673369519378631) (878179053565093381464431185467531975494506892012157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F02LogH4 = N3.frac (4258147253148388170259540) (37148292768339833889240531) := rfl
  have hInt19 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37148292768339833889240531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125454150509299054494918740781075996499215270287451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130559167777295515899481 : Int) * (4258147253148388170259540 : Int) * (125454150509299054494918740781075996499215270287451 : Int) = (555940161644230452813674019834142167736321298740 : Int) * 3377117524394530353567321 * 37148292768339833889240531 := rfl
  have hBridge23 : ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH4) = N3.frac (555940161644230452813674019834142167736321298740) (125454150509299054494918740781075996499215270287451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125454150509299054494918740781075996499215270287451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (878179053565093381464431185467531975494506892012157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125454150509299054494918740781075996499215270287451 + (555940161644230452813674019834142167736321298740 : Int) * 7) * (878179053565093381464431185467531975494506892012157 : Int) = (129345731640808667664614458919914991673369519378631 : Int) * 7 * 125454150509299054494918740781075996499215270287451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH4)) = N3.frac (129345731640808667664614458919914991673369519378631) (878179053565093381464431185467531975494506892012157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (878179053565093381464431185467531975494506892012157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (878179053565093381464431185467531975494506892012157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129345731640808667664614458919914991673369519378631 : Int) * 878179053565093381464431185467531975494506892012157 = (129345731640808667664614458919914991673369519378631 : Int) * 878179053565093381464431185467531975494506892012157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH4)) = q11EdgeS004G020082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 3 2 q11EdgeS004G020082F02LogH4 q11EdgeS004G020082F02LogH3 q11EdgeS004G020082F02LogH4_exact hBridge32
theorem q11EdgeS004G020082F02LogH2_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 2 4 = q11EdgeS004G020082F02LogH2 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH2 = N3.frac (3050150226743726726047449435867106329014953244984196636957509084985526873952) (14828569356754399128691994791246122011426671078271459436376381629923249606985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F02LogH3 = N3.frac (129345731640808667664614458919914991673369519378631) (878179053565093381464431185467531975494506892012157) := rfl
  have hInt19 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (878179053565093381464431185467531975494506892012157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2965713871350879825738398958249224402285334215654291887275276325984649921397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130559167777295515899481 : Int) * (129345731640808667664614458919914991673369519378631 : Int) * (2965713871350879825738398958249224402285334215654291887275276325984649921397 : Int) = (16887271078569380061810095523576385345923805865980949936446551800175390511 : Int) * 3377117524394530353567321 * 878179053565093381464431185467531975494506892012157 := rfl
  have hBridge23 : ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH3) = N3.frac (16887271078569380061810095523576385345923805865980949936446551800175390511) (2965713871350879825738398958249224402285334215654291887275276325984649921397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2965713871350879825738398958249224402285334215654291887275276325984649921397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14828569356754399128691994791246122011426671078271459436376381629923249606985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2965713871350879825738398958249224402285334215654291887275276325984649921397 + (16887271078569380061810095523576385345923805865980949936446551800175390511 : Int) * 5) * (14828569356754399128691994791246122011426671078271459436376381629923249606985 : Int) = (3050150226743726726047449435867106329014953244984196636957509084985526873952 : Int) * 5 * 2965713871350879825738398958249224402285334215654291887275276325984649921397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH3)) = N3.frac (3050150226743726726047449435867106329014953244984196636957509084985526873952) (14828569356754399128691994791246122011426671078271459436376381629923249606985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14828569356754399128691994791246122011426671078271459436376381629923249606985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14828569356754399128691994791246122011426671078271459436376381629923249606985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3050150226743726726047449435867106329014953244984196636957509084985526873952 : Int) * 14828569356754399128691994791246122011426671078271459436376381629923249606985 = (3050150226743726726047449435867106329014953244984196636957509084985526873952 : Int) * 14828569356754399128691994791246122011426671078271459436376381629923249606985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH3)) = q11EdgeS004G020082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 2 3 q11EdgeS004G020082F02LogH3 q11EdgeS004G020082F02LogH2 q11EdgeS004G020082F02LogH3_exact hBridge32
theorem q11EdgeS004G020082F02LogH1_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 1 5 = q11EdgeS004G020082F02LogH1 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH1 = N3.frac (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307) (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F02LogH2 = N3.frac (3050150226743726726047449435867106329014953244984196636957509084985526873952) (14828569356754399128691994791246122011426671078271459436376381629923249606985) := rfl
  have hInt19 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14828569356754399128691994791246122011426671078271459436376381629923249606985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130559167777295515899481 : Int) * (3050150226743726726047449435867106329014953244984196636957509084985526873952 : Int) * (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) = (398225075199390177896076215465419507977287977803701834274985252067427828257468226290726623389218912 : Int) * 3377117524394530353567321 * 14828569356754399128691994791246122011426671078271459436376381629923249606985 := rfl
  have hBridge23 : ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH2) = N3.frac (398225075199390177896076215465419507977287977803701834274985252067427828257468226290726623389218912) (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 + (398225075199390177896076215465419507977287977803701834274985252067427828257468226290726623389218912 : Int) * 3) * (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) = (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307 : Int) * 3 * 50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH2)) = N3.frac (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307) (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307 : Int) * 50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 = (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307 : Int) * 50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH2)) = q11EdgeS004G020082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 1 4 q11EdgeS004G020082F02LogH2 q11EdgeS004G020082F02LogH1 q11EdgeS004G020082F02LogH2_exact hBridge32
theorem q11EdgeS004G020082F02LogH0_exact : hsum (q11EdgeS004G020082F02LogY ^ 2) 0 6 = q11EdgeS004G020082F02LogH0 := by
  have hBridge1 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt2 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge6 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge8 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F02LogH0 = N3.frac (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052) (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F02LogH1 = N3.frac (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307) (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185) := rfl
  have hInt19 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130559167777295515899481 : Int) * (17090832220664393435500716757673088855705389358946467518078905734127523343922793739010923692052331307 : Int) * (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) = (2231364831351330641612044002070317526100132845759543743809493025789655312429853004805830505653206852848744192676111121351667 : Int) * 3377117524394530353567321 * 50077821436395009772813921626623008043184304143428297051411761446180286546995976538160591205989337185 := rfl
  have hBridge23 : ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH1) = N3.frac (2231364831351330641612044002070317526100132845759543743809493025789655312429853004805830505653206852848744192676111121351667) (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 + (2231364831351330641612044002070317526100132845759543743809493025789655312429853004805830505653206852848744192676111121351667 : Int) * 1) * (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) = (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052 : Int) * 1 * 169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH1)) = N3.frac (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052) (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052 : Int) * 169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 = (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052 : Int) * 169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F02LogY ^ 2) * q11EdgeS004G020082F02LogH1)) = q11EdgeS004G020082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 0 5 q11EdgeS004G020082F02LogH1 q11EdgeS004G020082F02LogH0 q11EdgeS004G020082F02LogH1_exact hBridge32
theorem q11EdgeS004G020082F02LogP0_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F02LogP0 := by
  have hBridge1 : q11EdgeS004G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082F02LogP1_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F02LogP1 := by
  have hBridge1 : q11EdgeS004G020082F02LogP1 = N3.frac (130559167777295515899481) (3377117524394530353567321) := rfl
  have hBridge2 : q11EdgeS004G020082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt4 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge8 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge10 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130559167777295515899481 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1 * 3377117524394530353567321 := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogP0 * (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130559167777295515899481 : Int) * 3377117524394530353567321 = (130559167777295515899481 : Int) * 3377117524394530353567321 := rfl
  have hBridge19 : (q11EdgeS004G020082F02LogP0 * (q11EdgeS004G020082F02LogY ^ 2)) = q11EdgeS004G020082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 0 q11EdgeS004G020082F02LogP0 q11EdgeS004G020082F02LogP1 q11EdgeS004G020082F02LogP0_exact hBridge19
theorem q11EdgeS004G020082F02LogP2_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F02LogP2 := by
  have hBridge1 : q11EdgeS004G020082F02LogP2 = N3.frac (17045696290699999741531309222094320064496069361) (11404922773572641317719885525552363318110479117041) := rfl
  have hBridge2 : q11EdgeS004G020082F02LogP1 = N3.frac (130559167777295515899481) (3377117524394530353567321) := rfl
  have hBridge3 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt4 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge8 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge10 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge9.trans hBridge8
  have hInt11 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11404922773572641317719885525552363318110479117041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130559167777295515899481 : Int) * (130559167777295515899481 : Int) * (11404922773572641317719885525552363318110479117041 : Int) = (17045696290699999741531309222094320064496069361 : Int) * 3377117524394530353567321 * 3377117524394530353567321 := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogP1 * (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (17045696290699999741531309222094320064496069361) (11404922773572641317719885525552363318110479117041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11404922773572641317719885525552363318110479117041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11404922773572641317719885525552363318110479117041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17045696290699999741531309222094320064496069361 : Int) * 11404922773572641317719885525552363318110479117041 = (17045696290699999741531309222094320064496069361 : Int) * 11404922773572641317719885525552363318110479117041 := rfl
  have hBridge19 : (q11EdgeS004G020082F02LogP1 * (q11EdgeS004G020082F02LogY ^ 2)) = q11EdgeS004G020082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 1 q11EdgeS004G020082F02LogP1 q11EdgeS004G020082F02LogP2 q11EdgeS004G020082F02LogP1_exact hBridge19
theorem q11EdgeS004G020082F02LogP3_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F02LogP3 := by
  have hBridge1 : q11EdgeS004G020082F02LogP3 = N3.frac (2225471921898325105300068991304624780976370534052308842367204879901641) (38515764562998439295303882574665251977731613190315479055523069168631817161) := rfl
  have hBridge2 : q11EdgeS004G020082F02LogP2 = N3.frac (17045696290699999741531309222094320064496069361) (11404922773572641317719885525552363318110479117041) := rfl
  have hBridge3 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt4 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge8 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge10 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge9.trans hBridge8
  have hInt11 : (11404922773572641317719885525552363318110479117041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38515764562998439295303882574665251977731613190315479055523069168631817161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17045696290699999741531309222094320064496069361 : Int) * (130559167777295515899481 : Int) * (38515764562998439295303882574665251977731613190315479055523069168631817161 : Int) = (2225471921898325105300068991304624780976370534052308842367204879901641 : Int) * 11404922773572641317719885525552363318110479117041 * 3377117524394530353567321 := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogP2 * (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (2225471921898325105300068991304624780976370534052308842367204879901641) (38515764562998439295303882574665251977731613190315479055523069168631817161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38515764562998439295303882574665251977731613190315479055523069168631817161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38515764562998439295303882574665251977731613190315479055523069168631817161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2225471921898325105300068991304624780976370534052308842367204879901641 : Int) * 38515764562998439295303882574665251977731613190315479055523069168631817161 = (2225471921898325105300068991304624780976370534052308842367204879901641 : Int) * 38515764562998439295303882574665251977731613190315479055523069168631817161 := rfl
  have hBridge19 : (q11EdgeS004G020082F02LogP2 * (q11EdgeS004G020082F02LogY ^ 2)) = q11EdgeS004G020082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 2 q11EdgeS004G020082F02LogP2 q11EdgeS004G020082F02LogP3 q11EdgeS004G020082F02LogP2_exact hBridge19
theorem q11EdgeS004G020082F02LogP4_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F02LogP4 := by
  have hBridge1 : q11EdgeS004G020082F02LogP4 = N3.frac (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321) (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681) := rfl
  have hBridge2 : q11EdgeS004G020082F02LogP3 = N3.frac (2225471921898325105300068991304624780976370534052308842367204879901641) (38515764562998439295303882574665251977731613190315479055523069168631817161) := rfl
  have hBridge3 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt4 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge8 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge10 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge9.trans hBridge8
  have hInt11 : (38515764562998439295303882574665251977731613190315479055523069168631817161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225471921898325105300068991304624780976370534052308842367204879901641 : Int) * (130559167777295515899481 : Int) * (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 : Int) = (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321 : Int) * 38515764562998439295303882574665251977731613190315479055523069168631817161 * 3377117524394530353567321 := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogP3 * (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321) (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321 : Int) * 130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 = (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321 : Int) * 130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 := rfl
  have hBridge19 : (q11EdgeS004G020082F02LogP3 * (q11EdgeS004G020082F02LogY ^ 2)) = q11EdgeS004G020082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 3 q11EdgeS004G020082F02LogP3 q11EdgeS004G020082F02LogP4 q11EdgeS004G020082F02LogP3_exact hBridge19
theorem q11EdgeS004G020082F02LogP5_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F02LogP5 := by
  have hBridge1 : q11EdgeS004G020082F02LogP5 = N3.frac (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401) (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601) := rfl
  have hBridge2 : q11EdgeS004G020082F02LogP4 = N3.frac (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321) (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681) := rfl
  have hBridge3 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt4 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge8 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge10 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge9.trans hBridge8
  have hInt11 : (130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290555762034783730094932392689935774823902580987679916600617760145068436968002003018922948321 : Int) * (130559167777295515899481 : Int) * (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 : Int) = (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401 : Int) * 130072263471155869539776419809410410501777413359554018315355224535533211810379159839378158976595681 * 3377117524394530353567321 := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogP4 * (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401) (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401 : Int) * 439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 = (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401 : Int) * 439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 := rfl
  have hBridge19 : (q11EdgeS004G020082F02LogP4 * (q11EdgeS004G020082F02LogY ^ 2)) = q11EdgeS004G020082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 4 q11EdgeS004G020082F02LogP4 q11EdgeS004G020082F02LogP5 q11EdgeS004G020082F02LogP4_exact hBridge19
theorem q11EdgeS004G020082F02LogP6_exact : (q11EdgeS004G020082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F02LogP6 := by
  have hBridge1 : q11EdgeS004G020082F02LogP6 = N3.frac (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881) (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921) := rfl
  have hBridge2 : q11EdgeS004G020082F02LogP5 = N3.frac (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401) (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601) := rfl
  have hBridge3 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hInt4 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge8 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge10 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge9.trans hBridge8
  have hInt11 : (439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37934718484159279774741258899485681440134039580707038847032713328559484542482056104816523580014486144953912793721401 : Int) * (130559167777295515899481 : Int) * (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 : Int) = (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881 : Int) * 439269320406103011654813619492610194925244516043777261593853713756985077569919046215456902195468583868576113291966631340601 * 3377117524394530353567321 := rfl
  have hBridge15 : (q11EdgeS004G020082F02LogP5 * (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881) (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881 : Int) * 1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 = (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881 : Int) * 1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 := rfl
  have hBridge19 : (q11EdgeS004G020082F02LogP5 * (q11EdgeS004G020082F02LogY ^ 2)) = q11EdgeS004G020082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02LogY ^ 2) 5 q11EdgeS004G020082F02LogP5 q11EdgeS004G020082F02LogP6 q11EdgeS004G020082F02LogP5_exact hBridge19
def q11EdgeS004G020082F02LogPositive : QI := ⟨((843134322153 : Rat) / 274877906944), ((1686268645809 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082F02LogPositive_exact : logPos q11EdgeS004G020082F02LogArgument q11EdgeS004G020082F02LogK = q11EdgeS004G020082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082F02LogArgument q11EdgeS004G020082F02LogK q11EdgeS004G020082F02LogDown q11EdgeS004G020082F02LogUp q11EdgeS004G020082F02LogY q11EdgeS004G020082F02LogH0 q11EdgeS004G020082F02LogP6 q11EdgeS004G020082F02LogPositive
    q11EdgeS004G020082F02LogDown_exact q11EdgeS004G020082F02LogUp_exact q11EdgeS004G020082F02LogY_exact q11EdgeS004G020082F02LogH0_exact q11EdgeS004G020082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F02LogDown = N3.frac (738181906085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082F02LogUp = N3.frac (369090953043) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082F02LogY = N3.frac (-361329721691) (1837693533861) := rfl
  have hBridge7 : q11EdgeS004G020082F02LogH0 = N3.frac (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052) (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385) := rfl
  have hBridge8 : q11EdgeS004G020082F02LogP6 = N3.frac (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881) (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (738181906085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738181906084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1837693533861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1837693533860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-361329721691 : Int) * 1 < (0 : Int) * 1837693533861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361329721690 rfl
  have hBridge16 : q11EdgeS004G020082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082F02LogY) = N3.frac (361329721691) (1837693533861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-361329721691) (1837693533861))
  have hInt18 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-361329721691 : Int) * (171350053187700990128715287506725242572319271522613789457443172822228910176848685797756737850908611642250547810083264187483052 : Int) * (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) = (-61913867030050046147333833102182081189460587319661902357536811524303987132494973230722546399788854096169592897109675372400078424939280932 : Int) * 1837693533861 * 169118688356349659487103243504654925046219138676854245713633679796439254864418832792950907345255404789401803617407153066131385 := rfl
  have hBridge22 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0) = N3.frac (-61913867030050046147333833102182081189460587319661902357536811524303987132494973230722546399788854096169592897109675372400078424939280932) (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61913867030050046147333833102182081189460587319661902357536811524303987132494973230722546399788854096169592897109675372400078424939280932 : Int) * (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) = (-123827734060100092294667666204364162378921174639323804715073623048607974264989946461445092799577708192339185794219350744800156849878561864 : Int) * 1 * 310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) = N3.frac (-123827734060100092294667666204364162378921174639323804715073623048607974264989946461445092799577708192339185794219350744800156849878561864) (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2726152420804173540052798496215648908006392027985579348182876414192621026477851870974769779979651772437275634426728709933929408628655346896682085259021770924981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361329721691 : Int) * (4952725275157824837356331633834851256339358862305350455274499354749770749553674120561252900451105142871699269516235253043022590425834492881 : Int) * (2726152420804173540052798496215648908006392027985579348182876414192621026477851870974769779979651772437275634426728709933929408628655346896682085259021770924981 : Int) = (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * 1837693533861 * 1483464119872326357499743948007009375905746823635761977202585797977662391011463907847304458747922596871496025730624711176943306087863977020934099921 := rfl
  have hBridge32 : ((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) = N3.frac (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771) (2726152420804173540052798496215648908006392027985579348182876414192621026477851870974769779979651772437275634426728709933929408628655346896682085259021770924981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1837693533861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-361329721691 : Int) * (-361329721691 : Int) * (3377117524394530353567321 : Int) = (130559167777295515899481 : Int) * 1837693533861 * 1837693533861 := rfl
  have hBridge37 : (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) = N3.frac (130559167777295515899481) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082F02LogY ^ 2) = (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogY) := pow_two q11EdgeS004G020082F02LogY
  have hBridge39 : (q11EdgeS004G020082F02LogY ^ 2) = N3.frac (130559167777295515899481) (3377117524394530353567321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3377117524394530353567321 - (130559167777295515899481 : Int) * 1) * (3377117524394530353567321 : Int) = (3246558356617234837667840 : Int) * 1 * 3377117524394530353567321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2)) = N3.frac (3246558356617234837667840) (3377117524394530353567321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2726152420804173540052798496215648908006392027985579348182876414192621026477851870974769779979651772437275634426728709933929408628655346896682085259021770924981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3377117524394530353567321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2620759526205971892187072130806268310013921297836341474316995198301499334381043822169446995186678706323790253176330048972002105907361724609312640601021470474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3246558356617234837667840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * 3377117524394530353567321 * (2620759526205971892187072130806268310013921297836341474316995198301499334381043822169446995186678706323790253176330048972002105907361724609312640601021470474240 : Int) = (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * 2726152420804173540052798496215648908006392027985579348182876414192621026477851870974769779979651772437275634426728709933929408628655346896682085259021770924981 * (3246558356617234837667840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))) = N3.frac (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771) (2620759526205971892187072130806268310013921297836341474316995198301499334381043822169446995186678706323790253176330048972002105907361724609312640601021470474240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2620759526205971892187072130806268310013921297836341474316995198301499334381043822169446995186678706323790253176330048972002105907361724609312640601021470474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * (1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 : Int) = (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * 1 * 2620759526205971892187072130806268310013921297836341474316995198301499334381043822169446995186678706323790253176330048972002105907361724609312640601021470474240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2)))) = N3.frac (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771) (1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G020082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G020082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((369090953043 : Int) * 1099511627776 - (738181906085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082F02LogUp - q11EdgeS004G020082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (738181906085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (738181906085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (738181906085 : Int) = (1 : Int) * 1099511627776 * (738181906085 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082F02LogUp - q11EdgeS004G020082F02LogDown) / q11EdgeS004G020082F02LogDown) = N3.frac (1) (738181906085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (100899241758929917849202277036041329935535969966699146761204315134607724373670187153523709314687130193465924747288706885422081077433426397458536663139326613258240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123827734060100092294667666204364162378921174639323804715073623048607974264989946461445092799577708192339185794219350744800156849878561864 : Int) * 1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 - (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * 310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485) * (100899241758929917849202277036041329935535969966699146761204315134607724373670187153523709314687130193465924747288706885422081077433426397458536663139326613258240 : Int) = (-40201396617176102303625071687350447367180886954545081267287308614001406796760000621888759179322226854004069919961296326140821993595898857200304697316564002521743 : Int) * 310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 * 1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) = N3.frac (-40201396617176102303625071687350447367180886954545081267287308614001406796760000621888759179322226854004069919961296326140821993595898857200304697316564002521743) (100899241758929917849202277036041329935535969966699146761204315134607724373670187153523709314687130193465924747288706885422081077433426397458536663139326613258240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (100899241758929917849202277036041329935535969966699146761204315134607724373670187153523709314687130193465924747288706885422081077433426397458536663139326613258240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1924500308207128865226789036484552954397887610753996787284933378879694449876216643400644480031721691006964201875471246441308614300411727856798871290957004800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40201396617176102303625071687350447367180886954545081267287308614001406796760000621888759179322226854004069919961296326140821993595898857200304697316564002521743 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 100899241758929917849202277036041329935535969966699146761204315134607724373670187153523709314687130193465924747288706885422081077433426397458536663139326613258240) * (1924500308207128865226789036484552954397887610753996787284933378879694449876216643400644480031721691006964201875471246441308614300411727856798871290957004800000000000000000000 : Int) = (5903029024353346735069838467839305581702926457560259303971673549264605221374345262574428540452843036570644027653804861308607742178215687679615363680051548275388718300352849133 : Int) * 100899241758929917849202277036041329935535969966699146761204315134607724373670187153523709314687130193465924747288706885422081077433426397458536663139326613258240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogK : Rat) * L2.lo)) = N3.frac (5903029024353346735069838467839305581702926457560259303971673549264605221374345262574428540452843036570644027653804861308607742178215687679615363680051548275388718300352849133) (1924500308207128865226789036484552954397887610753996787284933378879694449876216643400644480031721691006964201875471246441308614300411727856798871290957004800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33633080586309972616400759012013776645178656655566382253734771711535908124556729051174569771562376731155308249096235628474027025811142132486178887713108871086080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123827734060100092294667666204364162378921174639323804715073623048607974264989946461445092799577708192339185794219350744800156849878561864 : Int) * 1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 + (1789566845284758244582890649450246123509482237166166670664554994861093743882281532448906691238264349627209889574549284188118313447992658489119850781771 : Int) * 310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485) * (33633080586309972616400759012013776645178656655566382253734771711535908124556729051174569771562376731155308249096235628474027025811142132486178887713108871086080 : Int) = (-13400465447194269376590767340528429117280994644694938914565880443886645862717188021339134394063532134437120025790324443886744076208559528736478429997368994043003 : Int) * 310788320047517359401018784310224503811544527712079902532309088852347773396415479265278825449588786839045824969920084332158326332772327485 * 1310379763102985946093536065403134155006960648918170737158497599150749667190521911084723497593339353161895126588165024486001052953680862304656320300510735237120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) = N3.frac (-13400465447194269376590767340528429117280994644694938914565880443886645862717188021339134394063532134437120025790324443886744076208559528736478429997368994043003) (33633080586309972616400759012013776645178656655566382253734771711535908124556729051174569771562376731155308249096235628474027025811142132486178887713108871086080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33633080586309972616400759012013776645178656655566382253734771711535908124556729051174569771562376731155308249096235628474027025811142132486178887713108871086080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738181906085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6726616117261994523280151802402755329035731331113276450746954342307181624911345810234913954312475346231061649819247125694805405162228426497235777542621774217216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13400465447194269376590767340528429117280994644694938914565880443886645862717188021339134394063532134437120025790324443886744076208559528736478429997368994043003 : Int) * 738181906085 + (1 : Int) * 33633080586309972616400759012013776645178656655566382253734771711535908124556729051174569771562376731155308249096235628474027025811142132486178887713108871086080) * (6726616117261994523280151802402755329035731331113276450746954342307181624911345810234913954312475346231061649819247125694805405162228426497235777542621774217216 : Int) = (-2680093089429741465406974421025615653325807259777765563179698379052212516791010822506591092899891229610395132036805252491286585424093596540642397827531385629311 : Int) * 33633080586309972616400759012013776645178656655566382253734771711535908124556729051174569771562376731155308249096235628474027025811142132486178887713108871086080 * 738181906085 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogUp - q11EdgeS004G020082F02LogDown) / q11EdgeS004G020082F02LogDown)) = N3.frac (-2680093089429741465406974421025615653325807259777765563179698379052212516791010822506591092899891229610395132036805252491286585424093596540642397827531385629311) (6726616117261994523280151802402755329035731331113276450746954342307181624911345810234913954312475346231061649819247125694805405162228426497235777542621774217216) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6726616117261994523280151802402755329035731331113276450746954342307181624911345810234913954312475346231061649819247125694805405162228426497235777542621774217216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (641500102735709621742263012161517651465962536917998929094977792959898149958738881133548160010573897002321400625157082147102871433470575952266290430319001600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2680093089429741465406974421025615653325807259777765563179698379052212516791010822506591092899891229610395132036805252491286585424093596540642397827531385629311 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6726616117261994523280151802402755329035731331113276450746954342307181624911345810234913954312475346231061649819247125694805405162228426497235777542621774217216) * (641500102735709621742263012161517651465962536917998929094977792959898149958738881133548160010573897002321400625157082147102871433470575952266290430319001600000000000000000000 : Int) = (1967676343204159581671743384319395997610258611686669206398897749314218196926702707687537704908919183994107202422068643584668391094742921763959230515794416836357566307965825969 : Int) * 6726616117261994523280151802402755329035731331113276450746954342307181624911345810234913954312475346231061649819247125694805405162228426497235777542621774217216 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogUp - q11EdgeS004G020082F02LogDown) / q11EdgeS004G020082F02LogDown)) + ((q11EdgeS004G020082F02LogK : Rat) * L2.hi)) = N3.frac (1967676343204159581671743384319395997610258611686669206398897749314218196926702707687537704908919183994107202422068643584668391094742921763959230515794416836357566307965825969) (641500102735709621742263012161517651465962536917998929094977792959898149958738881133548160010573897002321400625157082147102871433470575952266290430319001600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1924500308207128865226789036484552954397887610753996787284933378879694449876216643400644480031721691006964201875471246441308614300411727856798871290957004800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3372537288612 : Int) * 1924500308207128865226789036484552954397887610753996787284933378879694449876216643400644480031721691006964201875471246441308614300411727856798871290957004800000000000000000000 ≤ (5903029024353346735069838467839305581702926457560259303971673549264605221374345262574428540452843036570644027653804861308607742178215687679615363680051548275388718300352849133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1892700448737651242834540685681267622306910986455431260828988566774569940326838966750063768000798259839338514350212016816604746418621700005602381001025839967281225384180318208 rfl
  have hInt115 : (5903029024353346735069838467839305581702926457560259303971673549264605221374345262574428540452843036570644027653804861308607742178215687679615363680051548275388718300352849133 : Int) * 1099511627776 < ((3372537288612 : Int)+1) * 1924500308207128865226789036484552954397887610753996787284933378879694449876216643400644480031721691006964201875471246441308614300411727856798871290957004800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31799859469477622392248350803285332090976624298565526455944812105124509549377676650580712030923431167625687525259229624703867881790027851196490289931164832718774615819681791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogK : Rat) * L2.lo))) = N3.frac (3372537288612) 1099511627776 := root129_rdn_cert (3372537288612 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (641500102735709621742263012161517651465962536917998929094977792959898149958738881133548160010573897002321400625157082147102871433470575952266290430319001600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3372537291618 : Int)-1) * 641500102735709621742263012161517651465962536917998929094977792959898149958738881133548160010573897002321400625157082147102871433470575952266290430319001600000000000000000000 < (1967676343204159581671743384319395997610258611686669206398897749314218196926702707687537704908919183994107202422068643584668391094742921763959230515794416836357566307965825969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415357076746547937097173994238988252517073258023352694923760849704468210901880274286241136148323700808947633410421162435157920227784993885960216120678362845359826555522514943 rfl
  have hInt119 : (1967676343204159581671743384319395997610258611686669206398897749314218196926702707687537704908919183994107202422068643584668391094742921763959230515794416836357566307965825969 : Int) * 1099511627776 ≤ (3372537291618 : Int) * 641500102735709621742263012161517651465962536917998929094977792959898149958738881133548160010573897002321400625157082147102871433470575952266290430319001600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226143025989161684645089017922529398948889278894646234171216943255429939056858606847307023862250196193373767214735919711944951205685582066306074309640638754640173444477485056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogUp - q11EdgeS004G020082F02LogDown) / q11EdgeS004G020082F02LogDown)) + ((q11EdgeS004G020082F02LogK : Rat) * L2.hi))) = N3.frac (3372537291618) 1099511627776 := root129_rup_cert (3372537291618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082F02LogPositive.lo = N3.frac (843134322153) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G020082F02LogPositive.hi = N3.frac (1686268645809) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3372537288612 : Int) * 274877906944 = (843134322153 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogK : Rat) * L2.lo))) = q11EdgeS004G020082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3372537291618 : Int) * 549755813888 = (1686268645809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082F02LogY * q11EdgeS004G020082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F02LogY) * q11EdgeS004G020082F02LogP6) / ((1 : Rat) - (q11EdgeS004G020082F02LogY ^ 2))))) + ((q11EdgeS004G020082F02LogUp - q11EdgeS004G020082F02LogDown) / q11EdgeS004G020082F02LogDown)) + ((q11EdgeS004G020082F02LogK : Rat) * L2.hi))) = q11EdgeS004G020082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082F02LogValue : QI := ⟨((843134322153 : Rat) / 274877906944), ((1686268645809 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082F02LogValue_exact : logI q11EdgeS004G020082F02LogArgument = q11EdgeS004G020082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082F02LogArgument q11EdgeS004G020082F02LogK q11EdgeS004G020082F02LogPositive q11EdgeS004G020082F02LogValue q11EdgeS004G020082F02LogK_exact q11EdgeS004G020082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F02LogArgument = N3.frac (712206019962493010002321052458834735685132521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (712206019962493010002321052458834735685132521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712206019962493010002321052458834735685132520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F02LogPositive.lo = N3.frac (843134322153) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G020082F02LogPositive.hi = N3.frac (1686268645809) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G020082F02LogValue.lo = N3.frac (843134322153) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G020082F02LogValue.hi = N3.frac (1686268645809) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (843134322153 : Int) * 274877906944 = (843134322153 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G020082F02LogPositive.lo = q11EdgeS004G020082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1686268645809 : Int) * 549755813888 = (1686268645809 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G020082F02LogPositive.hi = q11EdgeS004G020082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082F02AtanMagnitude : Rat := ((26312350430733573295789 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082F02AtanReduced : Rat := ((4457155457550000000000 : Rat) / 26312350430733573295789)
def q11EdgeS004G020082F02AtanRatio : Rat := ((-8483728600533573295789 : Rat) / 109706557180484293183156)
def q11EdgeS004G020082F02AtanDown : Rat := ((-42513221101 : Rat) / 549755813888)
def q11EdgeS004G020082F02AtanUp : Rat := ((-85026442201 : Rat) / 1099511627776)
def q11EdgeS004G020082F02AtanIndex : Nat := 1
theorem q11EdgeS004G020082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082F02AtanArgument = q11EdgeS004G020082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082F02AtanArgument = N3.frac (26312350430733573295789) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (26312350430733573295789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26312350430733573295789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082F02AtanMagnitude = N3.frac (26312350430733573295789) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26312350430733573295789 : Int) * 4457155457550000000000 = (26312350430733573295789 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082F02AtanArgument = q11EdgeS004G020082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082F02AtanMagnitude = q11EdgeS004G020082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G020082F02AtanMagnitude = N3.frac (26312350430733573295789) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (26312350430733573295789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21855194973183573295788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (26312350430733573295789 : Int) = (4457155457550000000000 : Int) * 1 * (26312350430733573295789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082F02AtanMagnitude) = N3.frac (4457155457550000000000) (26312350430733573295789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082F02AtanReduced = N3.frac (4457155457550000000000) (26312350430733573295789) := rfl
  have hInt14 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 26312350430733573295789 = (4457155457550000000000 : Int) * 26312350430733573295789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082F02AtanMagnitude) = q11EdgeS004G020082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082F02AtanIndex_exact : atIdx q11EdgeS004G020082F02AtanReduced = q11EdgeS004G020082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G020082F02AtanReduced = N3.frac (4457155457550000000000) (26312350430733573295789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26312350430733573295789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26312350430733573295788 rfl
  have hInt12 : (1 : Int) * 26312350430733573295789 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9344893229666426704211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26312350430733573295789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26312350430733573295788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4457155457550000000000 : Int) * 8 < (3 : Int) * 26312350430733573295789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43279807631800719887366 rfl
  have hBridge25 : q11EdgeS004G020082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G020082F02AtanIndex]
theorem q11EdgeS004G020082F02AtanRatio_exact : (q11EdgeS004G020082F02AtanReduced - (q11EdgeS004G020082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082F02AtanReduced * ((q11EdgeS004G020082F02AtanIndex : Rat) / 4)) = q11EdgeS004G020082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G020082F02AtanReduced = N3.frac (4457155457550000000000) (26312350430733573295789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G020082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G020082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105249401722934293183156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 4 - (1 : Int) * 26312350430733573295789) * (105249401722934293183156 : Int) = (-8483728600533573295789 : Int) * 26312350430733573295789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082F02AtanReduced - ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8483728600533573295789) (105249401722934293183156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (1 : Int) * (26312350430733573295789 : Int) = (1114288864387500000000 : Int) * 26312350430733573295789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082F02AtanReduced * ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114288864387500000000) (26312350430733573295789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26312350430733573295789 + (1114288864387500000000 : Int) * 1) * (26312350430733573295789 : Int) = (27426639295121073295789 : Int) * 1 * 26312350430733573295789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082F02AtanReduced * ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27426639295121073295789) (26312350430733573295789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (105249401722934293183156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26312350430733573295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109706557180484293183156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27426639295121073295789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8483728600533573295789 : Int) * 26312350430733573295789 * (109706557180484293183156 : Int) = (-8483728600533573295789 : Int) * 105249401722934293183156 * (27426639295121073295789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F02AtanReduced - ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F02AtanReduced * ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8483728600533573295789) (109706557180484293183156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082F02AtanRatio = N3.frac (-8483728600533573295789) (109706557180484293183156) := rfl
  have hInt35 : (109706557180484293183156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109706557180484293183156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8483728600533573295789 : Int) * 109706557180484293183156 = (-8483728600533573295789 : Int) * 109706557180484293183156 := rfl
  have hBridge38 : ((q11EdgeS004G020082F02AtanReduced - ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F02AtanReduced * ((q11EdgeS004G020082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082F02AtanDown_exact : rdn q11EdgeS004G020082F02AtanRatio = q11EdgeS004G020082F02AtanDown := by
  have hBridge1 : q11EdgeS004G020082F02AtanRatio = N3.frac (-8483728600533573295789) (109706557180484293183156) := rfl
  have hInt2 : 0 < (109706557180484293183156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85026442202 : Int) * 109706557180484293183156 ≤ (-8483728600533573295789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104380200115667717714248 rfl
  have hInt4 : (-8483728600533573295789 : Int) * 1099511627776 < ((-85026442202 : Int)+1) * 109706557180484293183156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5326357064816575468907 rfl
  have hBridge5 : (rdn q11EdgeS004G020082F02AtanRatio) = N3.frac (-85026442202) 1099511627776 := root129_rdn_cert (-85026442202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85026442202 : Int) * 549755813888 = (-42513221101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082F02AtanRatio) = q11EdgeS004G020082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082F02AtanUp_exact : rup q11EdgeS004G020082F02AtanRatio = q11EdgeS004G020082F02AtanUp := by
  have hBridge1 : q11EdgeS004G020082F02AtanRatio = N3.frac (-8483728600533573295789) (109706557180484293183156) := rfl
  have hInt2 : 0 < (109706557180484293183156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85026442201 : Int)-1) * 109706557180484293183156 < (-8483728600533573295789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104380200115667717714247 rfl
  have hInt4 : (-8483728600533573295789 : Int) * 1099511627776 ≤ (-85026442201 : Int) * 109706557180484293183156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5326357064816575468908 rfl
  have hBridge5 : (rup q11EdgeS004G020082F02AtanRatio) = N3.frac (-85026442201) 1099511627776 := root129_rup_cert (-85026442201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F02AtanUp = N3.frac (-85026442201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85026442201 : Int) * 1099511627776 = (-85026442201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082F02AtanRatio) = q11EdgeS004G020082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082F02AtanH0 : Rat := ((8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G020082F02AtanH1 : Rat := ((9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G020082F02AtanH2 : Rat := ((19050298324364375391506712161011368112403084820407308973583948266491772317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G020082F02AtanH3 : Rat := ((9001186291497160045605264110545988717200520859439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G020082F02AtanH4 : Rat := ((3308279638224787625572175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G020082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F02AtanP1 : Rat := ((1807373968382511652201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G020082F02AtanP2 : Rat := ((3266600661586748229435829771205538788144401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G020082F02AtanP3 : Rat := ((5903969000852979139796836794484797450997671849768674137477476601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G020082F02AtanP4 : Rat := ((10670679882278981229575595860153064678417876287436261253011087798956210957072827648801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G020082F02AtanP5 : Rat := ((19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G020082F02AtanP6 : Rat := ((34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G020082F02AtanH6_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 6 0 = q11EdgeS004G020082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082F02AtanH5_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 5 1 = q11EdgeS004G020082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1807373968382511652201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH6)) = q11EdgeS004G020082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F02AtanDown ^ 2) 5 0 q11EdgeS004G020082F02AtanH6 q11EdgeS004G020082F02AtanH5 q11EdgeS004G020082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e7f189024e73164 : q11EdgeS004G020082F02AtanH4 = N3.frac (3308279638224787625572175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanH4_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 4 2 = q11EdgeS004G020082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH4 = N3.frac (3308279638224787625572175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1e7f189024e73164
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1807373968382511652201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1807373968382511652201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH5) = N3.frac (-1807373968382511652201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1807373968382511652201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308279638224787625572175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH5)) = N3.frac (3308279638224787625572175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308279638224787625572175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308279638224787625572175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH5)) = q11EdgeS004G020082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F02AtanDown ^ 2) 4 1 q11EdgeS004G020082F02AtanH5 q11EdgeS004G020082F02AtanH4 q11EdgeS004G020082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0cb63e8bc6c3df48 : q11EdgeS004G020082F02AtanH3 = N3.frac (9001186291497160045605264110545988717200520859439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanH3_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 3 3 = q11EdgeS004G020082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH3 = N3.frac (9001186291497160045605264110545988717200520859439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cb63e8bc6c3df48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F02AtanH4 = N3.frac (3308279638224787625572175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1e7f189024e73164
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1807373968382511652201 : Int) * (3308279638224787625572175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5979298498257394397147970269430352417223107175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH4) = N3.frac (-5979298498257394397147970269430352417223107175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5979298498257394397147970269430352417223107175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001186291497160045605264110545988717200520859439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH4)) = N3.frac (9001186291497160045605264110545988717200520859439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001186291497160045605264110545988717200520859439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001186291497160045605264110545988717200520859439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH4)) = q11EdgeS004G020082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F02AtanDown ^ 2) 3 2 q11EdgeS004G020082F02AtanH4 q11EdgeS004G020082F02AtanH3 q11EdgeS004G020082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbed9c957dec8112 : q11EdgeS004G020082F02AtanH2 = N3.frac (19050298324364375391506712161011368112403084820407308973583948266491772317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanH2_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 2 4 = q11EdgeS004G020082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH2 = N3.frac (19050298324364375391506712161011368112403084820407308973583948266491772317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbed9c957dec8112
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F02AtanH3 = N3.frac (9001186291497160045605264110545988717200520859439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cb63e8bc6c3df48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1807373968382511652201 : Int) * (9001186291497160045605264110545988717200520859439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16268509787813485452486217844109288358277850089800511465313776375975239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH3) = N3.frac (-16268509787813485452486217844109288358277850089800511465313776375975239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16268509787813485452486217844109288358277850089800511465313776375975239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19050298324364375391506712161011368112403084820407308973583948266491772317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH3)) = N3.frac (19050298324364375391506712161011368112403084820407308973583948266491772317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19050298324364375391506712161011368112403084820407308973583948266491772317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19050298324364375391506712161011368112403084820407308973583948266491772317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH3)) = q11EdgeS004G020082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F02AtanDown ^ 2) 2 3 q11EdgeS004G020082F02AtanH3 q11EdgeS004G020082F02AtanH2 q11EdgeS004G020082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b8b8d01b87b0edf : q11EdgeS004G020082F02AtanH1 = N3.frac (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanH1_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 1 5 = q11EdgeS004G020082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH1 = N3.frac (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b8b8d01b87b0edf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F02AtanH2 = N3.frac (19050298324364375391506712161011368112403084820407308973583948266491772317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbed9c957dec8112
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1807373968382511652201 : Int) * (19050298324364375391506712161011368112403084820407308973583948266491772317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-34431013281377153316163598901231589969912430979118836050931570876777845487717521530948383919717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH2) = N3.frac (-34431013281377153316163598901231589969912430979118836050931570876777845487717521530948383919717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-34431013281377153316163598901231589969912430979118836050931570876777845487717521530948383919717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH2)) = N3.frac (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH2)) = q11EdgeS004G020082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F02AtanDown ^ 2) 1 4 q11EdgeS004G020082F02AtanH2 q11EdgeS004G020082F02AtanH1 q11EdgeS004G020082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0ac1249eaaf1a0b8 : q11EdgeS004G020082F02AtanH0 = N3.frac (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanH0_exact : hsum (-q11EdgeS004G020082F02AtanDown ^ 2) 0 6 = q11EdgeS004G020082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge8 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (-1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F02AtanH0 = N3.frac (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ac1249eaaf1a0b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F02AtanH1 = N3.frac (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b8b8d01b87b0edf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1807373968382511652201 : Int) * (9602541746439916382489500739480927364585258363247185653358572558164877557936656835017962594251163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17355383982821845654568063095096923944644701879642431170797489810895936804032711843815953111712378805364612543495759763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH1) = N3.frac (-17355383982821845654568063095096923944644701879642431170797489810895936804032711843815953111712378805364612543495759763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17355383982821845654568063095096923944644701879642431170797489810895936804032711843815953111712378805364612543495759763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH1)) = N3.frac (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F02AtanDown ^ 2)) * q11EdgeS004G020082F02AtanH1)) = q11EdgeS004G020082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F02AtanDown ^ 2) 0 5 q11EdgeS004G020082F02AtanH1 q11EdgeS004G020082F02AtanH0 q11EdgeS004G020082F02AtanH1_exact hBridge33
theorem q11EdgeS004G020082F02AtanP0_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f4ced37bf5eeaf0f : q11EdgeS004G020082F02AtanP1 = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanP1_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP1 = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4ced37bf5eeaf0f
  have hBridge2 : q11EdgeS004G020082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge10 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1807373968382511652201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02AtanP0 * (q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1807373968382511652201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1807373968382511652201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F02AtanP0 * (q11EdgeS004G020082F02AtanDown ^ 2)) = q11EdgeS004G020082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02AtanDown ^ 2) 0 q11EdgeS004G020082F02AtanP0 q11EdgeS004G020082F02AtanP1 q11EdgeS004G020082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_54d985830e166bf9 : q11EdgeS004G020082F02AtanP2 = N3.frac (3266600661586748229435829771205538788144401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanP2_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP2 = N3.frac (3266600661586748229435829771205538788144401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54d985830e166bf9
  have hBridge2 : q11EdgeS004G020082F02AtanP1 = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4ced37bf5eeaf0f
  have hBridge3 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge10 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1807373968382511652201 : Int) * (1807373968382511652201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3266600661586748229435829771205538788144401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02AtanP1 * (q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (3266600661586748229435829771205538788144401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3266600661586748229435829771205538788144401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3266600661586748229435829771205538788144401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F02AtanP1 * (q11EdgeS004G020082F02AtanDown ^ 2)) = q11EdgeS004G020082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02AtanDown ^ 2) 1 q11EdgeS004G020082F02AtanP1 q11EdgeS004G020082F02AtanP2 q11EdgeS004G020082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1000fa7de766a1f9 : q11EdgeS004G020082F02AtanP3 = N3.frac (5903969000852979139796836794484797450997671849768674137477476601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanP3_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP3 = N3.frac (5903969000852979139796836794484797450997671849768674137477476601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1000fa7de766a1f9
  have hBridge2 : q11EdgeS004G020082F02AtanP2 = N3.frac (3266600661586748229435829771205538788144401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54d985830e166bf9
  have hBridge3 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge10 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3266600661586748229435829771205538788144401 : Int) * (1807373968382511652201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5903969000852979139796836794484797450997671849768674137477476601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02AtanP2 * (q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (5903969000852979139796836794484797450997671849768674137477476601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5903969000852979139796836794484797450997671849768674137477476601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5903969000852979139796836794484797450997671849768674137477476601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F02AtanP2 * (q11EdgeS004G020082F02AtanDown ^ 2)) = q11EdgeS004G020082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02AtanDown ^ 2) 2 q11EdgeS004G020082F02AtanP2 q11EdgeS004G020082F02AtanP3 q11EdgeS004G020082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f8accf4e2723cabd : q11EdgeS004G020082F02AtanP4 = N3.frac (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanP4_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP4 = N3.frac (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8accf4e2723cabd
  have hBridge2 : q11EdgeS004G020082F02AtanP3 = N3.frac (5903969000852979139796836794484797450997671849768674137477476601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1000fa7de766a1f9
  have hBridge3 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge10 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5903969000852979139796836794484797450997671849768674137477476601 : Int) * (1807373968382511652201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02AtanP3 * (q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F02AtanP3 * (q11EdgeS004G020082F02AtanDown ^ 2)) = q11EdgeS004G020082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02AtanDown ^ 2) 3 q11EdgeS004G020082F02AtanP3 q11EdgeS004G020082F02AtanP4 q11EdgeS004G020082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a82b1a07711d53cb : q11EdgeS004G020082F02AtanP5 = N3.frac (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanP5_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP5 = N3.frac (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a82b1a07711d53cb
  have hBridge2 : q11EdgeS004G020082F02AtanP4 = N3.frac (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8accf4e2723cabd
  have hBridge3 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge10 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10670679882278981229575595860153064678417876287436261253011087798956210957072827648801 : Int) * (1807373968382511652201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02AtanP4 * (q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F02AtanP4 * (q11EdgeS004G020082F02AtanDown ^ 2)) = q11EdgeS004G020082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02AtanDown ^ 2) 4 q11EdgeS004G020082F02AtanP4 q11EdgeS004G020082F02AtanP5 q11EdgeS004G020082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3f2efbe46df397e : q11EdgeS004G020082F02AtanP6 = N3.frac (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanP6_exact : (q11EdgeS004G020082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G020082F02AtanP6 = N3.frac (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3f2efbe46df397e
  have hBridge2 : q11EdgeS004G020082F02AtanP5 = N3.frac (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a82b1a07711d53cb
  have hBridge3 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42513221101 : Int) * (-42513221101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1807373968382511652201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F02AtanDown ^ 2) = (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanDown) := pow_two q11EdgeS004G020082F02AtanDown
  have hBridge10 : (q11EdgeS004G020082F02AtanDown ^ 2) = N3.frac (1807373968382511652201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19285909044173994579774068937069245253688965538652020653340165973563422935880806949034200602993784686661001 : Int) * (1807373968382511652201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F02AtanP5 * (q11EdgeS004G020082F02AtanDown ^ 2)) = N3.frac (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F02AtanP5 * (q11EdgeS004G020082F02AtanDown ^ 2)) = q11EdgeS004G020082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F02AtanDown ^ 2) 5 q11EdgeS004G020082F02AtanP5 q11EdgeS004G020082F02AtanP6 q11EdgeS004G020082F02AtanP5_exact hBridge19
def q11EdgeS004G020082F02AtanSeries : QI := ⟨((-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073 : Rat) / (3465 * 2 ^ 507)), ((-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G020082F02AtanShifted : QI := ⟨((23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119 : Rat) / (330448150634765625 * 2 ^ 507)), ((23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G020082F02AtanPositive : QI := ⟨((194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687 : Rat) / (330448150634765625 * 2 ^ 507)), ((194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G020082F02AtanValue : QI := ⟨((771304748211 : Rat) / 549755813888), ((192826187053 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_31bb9db7a089a3b6 : q11EdgeS004G020082F02AtanSeries.lo = N3.frac (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b43c2d86eb05d66 : q11EdgeS004G020082F02AtanSeries.hi = N3.frac (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanSeries_exact : atser q11EdgeS004G020082F02AtanRatio = q11EdgeS004G020082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082F02AtanRatio q11EdgeS004G020082F02AtanDown q11EdgeS004G020082F02AtanUp q11EdgeS004G020082F02AtanH0 q11EdgeS004G020082F02AtanP6 q11EdgeS004G020082F02AtanSeries
    q11EdgeS004G020082F02AtanDown_exact q11EdgeS004G020082F02AtanUp_exact q11EdgeS004G020082F02AtanH0_exact q11EdgeS004G020082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F02AtanDown = N3.frac (-42513221101) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G020082F02AtanUp = N3.frac (-85026442201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082F02AtanH0 = N3.frac (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ac1249eaaf1a0b8
  have hBridge7 : q11EdgeS004G020082F02AtanP6 = N3.frac (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3f2efbe46df397e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42513221101 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42513221100 rfl
  have hBridge11 : q11EdgeS004G020082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-42513221101 : Int) * (8720433510129617864460431869512750873469838278738775021913416055514635323243188713343411731571566513699913210586943756397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-370733717912709967440445790134542359022554109798734809928501176846296981838422286162636171885979269401852155886193513899557144133097 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanH0) = N3.frac (-370733717912709967440445790134542359022554109798734809928501176846296981838422286162636171885979269401852155886193513899557144133097) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082F02AtanDown) = N3.frac (42513221101) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42513221101) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42513221101 : Int) * (34856849963032924798741954878323781891339821180141403537797704575934229167108410225182622462821063382374553095650720578502513201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1481876969362802408511622654387144491813029774957154239046857425246971328215282920739798026864921019774824282151463085423847971198284254301 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) = N3.frac (1481876969362802408511622654387144491813029774957154239046857425246971328215282920739798026864921019774824282151463085423847971198284254301) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1481876969362802408511622654387144491813029774957154239046857425246971328215282920739798026864921019774824282151463085423847971198284254301 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (113990536104830954500894050337472653216386905765934941465142878865151640631944840056907540528070847674986483242420237340295997784483404177 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) / (13 : Rat)) = N3.frac (113990536104830954500894050337472653216386905765934941465142878865151640631944840056907540528070847674986483242420237340295997784483404177) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-370733717912709967440445790134542359022554109798734809928501176846296981838422286162636171885979269401852155886193513899557144133097 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (113990536104830954500894050337472653216386905765934941465142878865151640631944840056907540528070847674986483242420237340295997784483404177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanH0) - (((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) / (13 : Rat))) = N3.frac (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-370733717912709967440445790134542359022554109798734809928501176846296981838422286162636171885979269401852155886193513899557144133097 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (113990536104830954500894050337472653216386905765934941465142878865151640631944840056907540528070847674986483242420237340295997784483404177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-112047390946600011766253758244172080832347738644343072733780388578929434881269600732982812798715367620532815115255137615606242437811679141192932011807503463 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanH0) + (((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) / (13 : Rat))) = N3.frac (-112047390946600011766253758244172080832347738644343072733780388578929434881269600732982812798715367620532815115255137615606242437811679141192932011807503463) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-85026442201 : Int) * 549755813888 - (-42513221101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G020082F02AtanUp - q11EdgeS004G020082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-112047390946600011766253758244172080832347738644343072733780388578929434881269600732982812798715367620532815115255137615606242437811679141192932011807503463 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanH0) + (((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F02AtanUp - q11EdgeS004G020082F02AtanDown)) = N3.frac (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082F02AtanSeries.lo = N3.frac (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31bb9db7a089a3b6
  have hBridge53 : q11EdgeS004G020082F02AtanSeries.hi = N3.frac (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b43c2d86eb05d66
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanH0) - (((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) / (13 : Rat))) = q11EdgeS004G020082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082F02AtanDown * q11EdgeS004G020082F02AtanH0) + (((-q11EdgeS004G020082F02AtanDown) * q11EdgeS004G020082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F02AtanUp - q11EdgeS004G020082F02AtanDown)) = q11EdgeS004G020082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_48dca23a2e75ec77 : q11EdgeS004G020082F02AtanShifted.lo = N3.frac (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afc98685a3cc16b6 : q11EdgeS004G020082F02AtanShifted.hi = N3.frac (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanShifted_exact : atanS q11EdgeS004G020082F02AtanReduced = q11EdgeS004G020082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082F02AtanReduced q11EdgeS004G020082F02AtanRatio q11EdgeS004G020082F02AtanIndex q11EdgeS004G020082F02AtanSeries q11EdgeS004G020082F02AtanShifted
    q11EdgeS004G020082F02AtanIndex_exact q11EdgeS004G020082F02AtanRatio_exact q11EdgeS004G020082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082F02AtanSeries.lo = N3.frac (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31bb9db7a089a3b6
  have hBridge9 : q11EdgeS004G020082F02AtanSeries.hi = N3.frac (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b43c2d86eb05d66
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-112047390946600801720668964722686772028116577329829862295037346508073788321420136233852392176456961989788674646229525271935112410056447392457578481798450073 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G020082F02AtanSeries.lo) = N3.frac (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-112047390945279594441199447565249078586103436734013618075048195581160028281525714859568446603193289904820534880871739139491047864040594273550264298357027943 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G020082F02AtanSeries.hi) = N3.frac (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082F02AtanShifted.lo = N3.frac (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48dca23a2e75ec77
  have hBridge21 : q11EdgeS004G020082F02AtanShifted.hi = N3.frac (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afc98685a3cc16b6
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G020082F02AtanSeries.lo) = q11EdgeS004G020082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G020082F02AtanSeries.hi) = q11EdgeS004G020082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bf81197390f47e16 : q11EdgeS004G020082F02AtanPositive.lo = N3.frac (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a16e9c17574ced85 : q11EdgeS004G020082F02AtanPositive.hi = N3.frac (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F02AtanPositive_exact : atanP q11EdgeS004G020082F02AtanMagnitude = q11EdgeS004G020082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082F02AtanMagnitude q11EdgeS004G020082F02AtanReduced q11EdgeS004G020082F02AtanShifted q11EdgeS004G020082F02AtanPositive
    q11EdgeS004G020082F02AtanReduced_exact q11EdgeS004G020082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F02AtanMagnitude = N3.frac (26312350430733573295789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (26312350430733573295789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21855194973183573295788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082F02AtanShifted.lo = N3.frac (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48dca23a2e75ec77
  have hBridge24 : q11EdgeS004G020082F02AtanShifted.hi = N3.frac (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afc98685a3cc16b6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (23233042857238807975546343864216942366090613986253197646892257428031632683856558184849253320602968149641010395634988632670117532207824074729851255701205743210326753779273 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F02AtanShifted.hi) = N3.frac (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (23233042857112807830361526973284297796084277737427151869383388153183095216781431522648331299116068334831993627365015244379408316060938774637599453381880838858708507976119 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F02AtanShifted.lo) = N3.frac (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082F02AtanPositive.lo = N3.frac (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf81197390f47e16
  have hBridge46 : q11EdgeS004G020082F02AtanPositive.hi = N3.frac (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a16e9c17574ced85
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F02AtanShifted.hi) = q11EdgeS004G020082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F02AtanShifted.lo) = q11EdgeS004G020082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082F02AtanValue_exact : atanI q11EdgeS004G020082F02AtanArgument = q11EdgeS004G020082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082F02AtanArgument q11EdgeS004G020082F02AtanMagnitude q11EdgeS004G020082F02AtanPositive q11EdgeS004G020082F02AtanValue
    q11EdgeS004G020082F02AtanMagnitude_exact q11EdgeS004G020082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F02AtanArgument = N3.frac (26312350430733573295789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (26312350430733573295789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26312350430733573295789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F02AtanPositive.lo = N3.frac (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf81197390f47e16
  have hBridge10 : q11EdgeS004G020082F02AtanPositive.hi = N3.frac (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a16e9c17574ced85
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1542609496422 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114396310814585123212744001914496987859927505889055437341980656379504314433783827980355283855767677849071252188653775238619003020164593909790562301301457843233146758234112 rfl
  have hInt13 : (194252806174278778881922186670877318985785820940241004556831660152653248947234765926935282696711178405034064968677784564541319662238278083164377372403276529771615476277687 : Int) * 1099511627776 < ((1542609496422 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24059480889029764233492598421289524132634318934421363140924673093800172926350416803220532427304318055809391860442851300039905597163200120114019584650542156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS004G020082F02AtanPositive.lo) = N3.frac (1542609496422) 1099511627776 := root129_rdn_cert (1542609496422 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1542609496424 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114479144604309348431640892720017992050229922890682009604873196976554457466056073985017233872540072343330116779159552250194370958790908042685259606350949402919519310053375 rfl
  have hInt17 : (194252806174404779027799282520328037993023340190745982894303338551619170416724419236502727154998749443760960818363117932356432098630646515949923717809240404272756631510601 : Int) * 1099511627776 ≤ (1542609496424 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23976647099305539014595707615768519942331901932794790878032132496750029894078170798558582410531923561550527269937074288464537658536885987219322279601050597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS004G020082F02AtanPositive.hi) = N3.frac (1542609496424) 1099511627776 := root129_rup_cert (1542609496424 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082F02AtanValue.lo = N3.frac (771304748211) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G020082F02AtanValue.hi = N3.frac (192826187053) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542609496422 : Int) * 549755813888 = (771304748211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082F02AtanPositive.lo) = q11EdgeS004G020082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542609496424 : Int) * 137438953472 = (192826187053 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082F02AtanPositive.hi) = q11EdgeS004G020082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082F02 : EV := ⟨⟨((1937818921627 : Rat) / 549755813888), ((3875637850125 : Rat) / 1099511627776)⟩, ⟨((843134322153 : Rat) / 549755813888), ((1686268645809 : Rat) / 1099511627776)⟩, ⟨((771304748211 : Rat) / 549755813888), ((192826187053 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G020082F02AtU_exact : edge q11EdgeS004G020082F02U q11EdgeS004G020082Y = q11EdgeS004G020082F02 := by
  refine q11Edge082_exact q11EdgeS004G020082F02U q11EdgeS004G020082Y q11EdgeS004G020082F02LogArgument q11EdgeS004G020082F02AtanArgument q11EdgeS004G020082F02LogValue q11EdgeS004G020082F02AtanValue q11EdgeS004G020082F02
    q11EdgeS004G020082F02LogArgument_exact q11EdgeS004G020082F02AtanArgument_exact q11EdgeS004G020082F02LogValue_exact q11EdgeS004G020082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F02U = N3.frac (26312350430733573295789) (5757660409708729805000) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (5757660409708729805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757660409708729804999 rfl
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (26312350430733573295789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26312350430733573295789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082F02LogValue.lo = N3.frac (843134322153) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G020082F02LogValue.hi = N3.frac (1686268645809) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (843134322153 : Int) * (549755813888 : Int) = (843134322153 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) = N3.frac (843134322153) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1686268645809 : Int) * (1099511627776 : Int) = (1686268645809 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) = N3.frac (1686268645809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082F02AtanValue.lo = N3.frac (771304748211) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G020082F02AtanValue.hi = N3.frac (192826187053) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((843134322153 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (293378508265 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) - (1 : Rat)) = N3.frac (293378508265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (633061456926027658193291706368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26312350430733573295789 : Int) * (293378508265 : Int) * (633061456926027658193291706368000 : Int) = (1543895623662909188634323285239217 : Int) * 5757660409708729805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) - (1 : Rat))) = N3.frac (1543895623662909188634323285239217) (633061456926027658193291706368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (771304748211 : Int) * (4945792632234591079635091456 : Int) = (5371601824879511326473515625 : Int) * 1151532081941745961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.lo) = N3.frac (5371601824879511326473515625) (4945792632234591079635091456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (633061456926027658193291706368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (633061456926027658193291706368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1543895623662909188634323285239217 : Int) * 4945792632234591079635091456 + (5371601824879511326473515625 : Int) * 633061456926027658193291706368000) * (633061456926027658193291706368000 : Int) = (2231460657247486638422933285239217 : Int) * 633061456926027658193291706368000 * 4945792632234591079635091456 := rfl
  have hBridge57 : ((q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.lo)) = N3.frac (2231460657247486638422933285239217) (633061456926027658193291706368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1686268645809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (586757018033 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) - (1 : Rat)) = N3.frac (586757018033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26312350430733573295789 : Int) * (586757018033 : Int) * (6330614569260276581932917063680000 : Int) = (15438956276176554583735793515963037 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) - (1 : Rat))) = N3.frac (15438956276176554583735793515963037) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1236448158058647769908772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (192826187053 : Int) * (1236448158058647769908772864 : Int) = (1342900456221618907968984375 : Int) * 1151532081941745961 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.hi) = N3.frac (1342900456221618907968984375) (1236448158058647769908772864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1236448158058647769908772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15438956276176554583735793515963037 : Int) * 1236448158058647769908772864 + (1342900456221618907968984375 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (22314606612031243392536993515963037 : Int) * 6330614569260276581932917063680000 * 1236448158058647769908772864 := rfl
  have hBridge77 : ((q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.hi)) = N3.frac (22314606612031243392536993515963037) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (633061456926027658193291706368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3875637843254 : Int) * 633061456926027658193291706368000 ≤ (2231460657247486638422933285239217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261991679408350863061819580219392 rfl
  have hInt80 : (2231460657247486638422933285239217 : Int) * 1099511627776 < ((3875637843254 : Int)+1) * 633061456926027658193291706368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371069777517676795131472126148607 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.lo))) = N3.frac (3875637843254) 1099511627776 := root129_rdn_cert (3875637843254 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3875637850125 : Int)-1) * 6330614569260276581932917063680000 < (22314606612031243392536993515963037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3994299301480441964926248222195711 rfl
  have hInt84 : (22314606612031243392536993515963037 : Int) * 1099511627776 ≤ (3875637850125 : Int) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2336315267779834617006668841484288 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.hi))) = N3.frac (3875637850125) 1099511627776 := root129_rup_cert (3875637850125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082F02.g.lo = N3.frac (1937818921627) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3875637843254 : Int) * 549755813888 = (1937818921627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.lo))) = q11EdgeS004G020082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082F02.g.hi = N3.frac (3875637850125) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3875637850125 : Int) * 1099511627776 = (3875637850125 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F02AtanValue.hi))) = q11EdgeS004G020082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082F02.l.lo = N3.frac (843134322153) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843134322153 : Int) * 549755813888 = (843134322153 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.lo) = q11EdgeS004G020082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082F02.l.hi = N3.frac (1686268645809) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1686268645809 : Int) * 1099511627776 = (1686268645809 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F02LogValue.hi) = q11EdgeS004G020082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082F02.a.lo = N3.frac (771304748211) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (771304748211 : Int) * 549755813888 = (771304748211 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G020082F02AtanValue.lo = q11EdgeS004G020082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082F02.a.hi = N3.frac (192826187053) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192826187053 : Int) * 137438953472 = (192826187053 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G020082F02AtanValue.hi = q11EdgeS004G020082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082F02_exact : edge (q11EdgeS004G020082X + frequencyEdge 2) q11EdgeS004G020082Y = q11EdgeS004G020082F02 := by
  rw [q11EdgeS004G020082F02U_exact]
  exact q11EdgeS004G020082F02AtU_exact

end Li2Lean.P0.Q11Data
end
