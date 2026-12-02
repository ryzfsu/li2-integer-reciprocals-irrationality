/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P05U : Rat := ((3812593734709198031357 : Rat) / 2515515280229030402500)
def q11EdgeS002G022082P05LogArgument : Rat := ((14739280188566476531912254281756644355261449 : Rat) / 6327817125065737354199055325269312006250000)
def q11EdgeS002G022082P05AtanArgument : Rat := ((3812593734709198031357 : Rat) / 451009093725000000000)
theorem q11EdgeS002G022082P05U_exact : q11EdgeS002G022082X - pinnedEdge 5 = q11EdgeS002G022082P05U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (28 : Int) * 5031030560458060805000) * (2515515280229030402500 : Int) = (3812593734709198031357 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 5) = N3.frac (3812593734709198031357) (2515515280229030402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P05U = N3.frac (3812593734709198031357) (2515515280229030402500) := rfl
  have hInt9 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3812593734709198031357 : Int) * 2515515280229030402500 = (3812593734709198031357 : Int) * 2515515280229030402500 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 5) = q11EdgeS002G022082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P05LogArgument_exact : q11EdgeS002G022082P05U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P05LogArgument := by
  have hBridge1 : q11EdgeS002G022082P05U = N3.frac (3812593734709198031357) (2515515280229030402500) := rfl
  have hInt2 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3812593734709198031357 : Int) * (3812593734709198031357 : Int) * (6327817125065737354199055325269312006250000 : Int) = (14535870985943830697536629281756644355261449 : Int) * 2515515280229030402500 * 2515515280229030402500 := rfl
  have hBridge6 : (q11EdgeS002G022082P05U * q11EdgeS002G022082P05U) = N3.frac (14535870985943830697536629281756644355261449) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05U ^ 2) = (q11EdgeS002G022082P05U * q11EdgeS002G022082P05U) := pow_two q11EdgeS002G022082P05U
  have hBridge8 : (q11EdgeS002G022082P05U ^ 2) = N3.frac (14535870985943830697536629281756644355261449) (6327817125065737354199055325269312006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14535870985943830697536629281756644355261449 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 6327817125065737354199055325269312006250000) * (6327817125065737354199055325269312006250000 : Int) = (14739280188566476531912254281756644355261449 : Int) * 6327817125065737354199055325269312006250000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P05U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (14739280188566476531912254281756644355261449) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P05LogArgument = N3.frac (14739280188566476531912254281756644355261449) (6327817125065737354199055325269312006250000) := rfl
  have hInt23 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14739280188566476531912254281756644355261449 : Int) * 6327817125065737354199055325269312006250000 = (14739280188566476531912254281756644355261449 : Int) * 6327817125065737354199055325269312006250000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P05U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P05AtanArgument_exact : q11EdgeS002G022082P05U / q11EdgeS002G022082Y = q11EdgeS002G022082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P05U = N3.frac (3812593734709198031357) (2515515280229030402500) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3812593734709198031357 : Int) * 1006206112091612161 * (451009093725000000000 : Int) = (3812593734709198031357 : Int) * 2515515280229030402500 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P05U / q11EdgeS002G022082Y) = N3.frac (3812593734709198031357) (451009093725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P05AtanArgument = N3.frac (3812593734709198031357) (451009093725000000000) := rfl
  have hInt10 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3812593734709198031357 : Int) * 451009093725000000000 = (3812593734709198031357 : Int) * 451009093725000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P05U / q11EdgeS002G022082Y) = q11EdgeS002G022082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P05LogK : Int := 1
def q11EdgeS002G022082P05LogDown : Rat := ((1280537160925 : Rat) / 1099511627776)
def q11EdgeS002G022082P05LogUp : Rat := ((640268580463 : Rat) / 549755813888)
def q11EdgeS002G022082P05LogY : Rat := ((181025533149 : Rat) / 2380048788701)
theorem q11EdgeS002G022082P05LogK_exact : logRed q11EdgeS002G022082P05LogArgument = q11EdgeS002G022082P05LogK := by
  have hBridge1 : q11EdgeS002G022082P05LogArgument = N3.frac (14739280188566476531912254281756644355261449) (6327817125065737354199055325269312006250000) := rfl
  have hInt2 : (6327817125065737354199055325269312006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-690888087545020862110394727708997103738951 : Int) * 14739280188566476531912254281756644355261449 + (1609274241022431255539311548367338219124968 : Int) * 6327817125065737354199055325269312006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P05LogArgument.num = (14739280188566476531912254281756644355261449 : Int) ∧ q11EdgeS002G022082P05LogArgument.den = (6327817125065737354199055325269312006250000 : Nat) := N3.canonical hInt2 (-690888087545020862110394727708997103738951) (1609274241022431255539311548367338219124968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14739280188566476531912254281756644355261449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14739280188566476531912254281756644355261449 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14739280188566476531912254281756644355261449 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6327817125065737354199055325269312006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6327817125065737354199055325269312006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6327817125065737354199055325269312006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12655634250131474708398110650538624012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14739280188566476531912254281756644355261449 : Int) * 1 * (12655634250131474708398110650538624012500000 : Int) = (14739280188566476531912254281756644355261449 : Int) * 6327817125065737354199055325269312006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P05LogArgument / pow2z (1 : Int)) = N3.frac (14739280188566476531912254281756644355261449) (12655634250131474708398110650538624012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12655634250131474708398110650538624012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12655634250131474708398110650538624012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14739280188566476531912254281756644355261449 : Int) * 3 ≤ (4 : Int) * 12655634250131474708398110650538624012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6404696434826469237855679756884562984215653 rfl
  have hBridge42 : (q11EdgeS002G022082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12655634250131474708398110650538624012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12655634250131474708398110650538624012499999 rfl
  have hInt45 : (2 : Int) * 12655634250131474708398110650538624012500000 ≤ (14739280188566476531912254281756644355261449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18906572065436480178940541544192685040784347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14739280188566476531912254281756644355261449 : Int) - (Nat.log2 6327817125065737354199055325269312006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G022082P05LogDown_exact : rdn (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK) = q11EdgeS002G022082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogArgument = N3.frac (14739280188566476531912254281756644355261449) (6327817125065737354199055325269312006250000) := rfl
  have hInt10 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12655634250131474708398110650538624012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14739280188566476531912254281756644355261449 : Int) * 1 * (12655634250131474708398110650538624012500000 : Int) = (14739280188566476531912254281756644355261449 : Int) * 6327817125065737354199055325269312006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK) = N3.frac (14739280188566476531912254281756644355261449) (12655634250131474708398110650538624012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12655634250131474708398110650538624012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280537160925 : Int) * 12655634250131474708398110650538624012500000 ≤ (14739280188566476531912254281756644355261449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8724904512187048261139360734256108487907424 rfl
  have hInt18 : (14739280188566476531912254281756644355261449 : Int) * 1099511627776 < ((1280537160925 : Int)+1) * 12655634250131474708398110650538624012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3930729737944426447258749916282515524592575 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK)) = N3.frac (1280537160925) 1099511627776 := root129_rdn_cert (1280537160925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P05LogDown = N3.frac (1280537160925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280537160925 : Int) * 1099511627776 = (1280537160925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK)) = q11EdgeS002G022082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P05LogUp_exact : rup (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK) = q11EdgeS002G022082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogArgument = N3.frac (14739280188566476531912254281756644355261449) (6327817125065737354199055325269312006250000) := rfl
  have hInt10 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12655634250131474708398110650538624012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14739280188566476531912254281756644355261449 : Int) * 1 * (12655634250131474708398110650538624012500000 : Int) = (14739280188566476531912254281756644355261449 : Int) * 6327817125065737354199055325269312006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK) = N3.frac (14739280188566476531912254281756644355261449) (12655634250131474708398110650538624012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12655634250131474708398110650538624012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280537160926 : Int)-1) * 12655634250131474708398110650538624012500000 < (14739280188566476531912254281756644355261449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8724904512187048261139360734256108487907423 rfl
  have hInt18 : (14739280188566476531912254281756644355261449 : Int) * 1099511627776 ≤ (1280537160926 : Int) * 12655634250131474708398110650538624012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3930729737944426447258749916282515524592576 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK)) = N3.frac (1280537160926) 1099511627776 := root129_rup_cert (1280537160926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P05LogUp = N3.frac (640268580463) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280537160926 : Int) * 549755813888 = (640268580463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P05LogArgument / pow2z q11EdgeS002G022082P05LogK)) = q11EdgeS002G022082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P05LogY_exact : logCoordinate q11EdgeS002G022082P05LogDown = q11EdgeS002G022082P05LogY := by
  have hBridge1 : q11EdgeS002G022082P05LogDown = N3.frac (1280537160925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1280537160925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (181025533149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P05LogDown - (1 : Rat)) = N3.frac (181025533149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1280537160925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2380048788701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P05LogDown + (1 : Rat)) = N3.frac (2380048788701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181025533149 : Int) * 1099511627776 * (2380048788701 : Int) = (181025533149 : Int) * 1099511627776 * (2380048788701 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P05LogDown - (1 : Rat)) / (q11EdgeS002G022082P05LogDown + (1 : Rat))) = N3.frac (181025533149) (2380048788701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P05LogDown = ((q11EdgeS002G022082P05LogDown - (1 : Rat)) / (q11EdgeS002G022082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P05LogDown = N3.frac (181025533149) (2380048788701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt23 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181025533149 : Int) * 2380048788701 = (181025533149 : Int) * 2380048788701 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P05LogDown = q11EdgeS002G022082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P05LogH0 : Rat := ((2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812 : Rat) / 2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385)
def q11EdgeS002G022082P05LogH1 : Rat := ((397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081 : Rat) / 1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155)
def q11EdgeS002G022082P05LogH2 : Rat := ((14054158640099554825151322316398785534676487876843309155435572616389274004832 : Rat) / 69980314206073234897500856998140044513550754568225708126404256056088711647385)
def q11EdgeS002G022082P05LogH3 : Rat := ((354564338929323014125938917663389035250863812784871 : Rat) / 2470780494943917574604340672117804040711658883699677)
def q11EdgeS002G022082P05LogH4 : Rat := ((62605886795434988078647220 : Rat) / 560798591423112637181472699)
def q11EdgeS002G022082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P05LogP1 : Rat := ((32770243651879697856201 : Rat) / 5664632236597097345267401)
def q11EdgeS002G022082P05LogP2 : Rat := ((1073888869003561635975712130777906635274152401 : Rat) / 32088058375895033436420008728802649879372193294801)
def q11EdgeS002G022082P05LogP3 : Rat := ((35191599892288234133580803334029778924013199580781861124067056888601 : Rat) / 181767049885904506227274953241922193541690271605781060068582483262568082201)
def q11EdgeS002G022082P05LogP4 : Rat := ((1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801 : Rat) / 1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601)
def q11EdgeS002G022082P05LogP5 : Rat := ((37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001 : Rat) / 5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001)
def q11EdgeS002G022082P05LogP6 : Rat := ((1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201 : Rat) / 33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401)
theorem q11EdgeS002G022082P05LogH6_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 6 0 = q11EdgeS002G022082P05LogH6 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P05LogH5_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 5 1 = q11EdgeS002G022082P05LogH5 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32770243651879697856201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5664632236597097345267401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH6)) = q11EdgeS002G022082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 5 0 q11EdgeS002G022082P05LogH6 q11EdgeS002G022082P05LogH5 q11EdgeS002G022082P05LogH6_exact hBridge32
theorem q11EdgeS002G022082P05LogH4_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 4 2 = q11EdgeS002G022082P05LogH4 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH4 = N3.frac (62605886795434988078647220) (560798591423112637181472699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62310954602568070797941411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32770243651879697856201 : Int) * (1 : Int) * (62310954602568070797941411 : Int) = (32770243651879697856201 : Int) * 5664632236597097345267401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH5) = N3.frac (32770243651879697856201) (62310954602568070797941411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62310954602568070797941411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560798591423112637181472699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62310954602568070797941411 + (32770243651879697856201 : Int) * 9) * (560798591423112637181472699 : Int) = (62605886795434988078647220 : Int) * 9 * 62310954602568070797941411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH5)) = N3.frac (62605886795434988078647220) (560798591423112637181472699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560798591423112637181472699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560798591423112637181472699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62605886795434988078647220 : Int) * 560798591423112637181472699 = (62605886795434988078647220 : Int) * 560798591423112637181472699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH5)) = q11EdgeS002G022082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 4 1 q11EdgeS002G022082P05LogH5 q11EdgeS002G022082P05LogH4 q11EdgeS002G022082P05LogH5_exact hBridge32
theorem q11EdgeS002G022082P05LogH3_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 3 3 = q11EdgeS002G022082P05LogH3 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH3 = N3.frac (354564338929323014125938917663389035250863812784871) (2470780494943917574604340672117804040711658883699677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P05LogH4 = N3.frac (62605886795434988078647220) (560798591423112637181472699) := rfl
  have hInt19 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560798591423112637181472699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352968642134845367800620096016829148673094126242811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32770243651879697856201 : Int) * (62605886795434988078647220 : Int) * (352968642134845367800620096016829148673094126242811 : Int) = (227956684925378046474117378079983796824240934580 : Int) * 5664632236597097345267401 * 560798591423112637181472699 := rfl
  have hBridge23 : ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH4) = N3.frac (227956684925378046474117378079983796824240934580) (352968642134845367800620096016829148673094126242811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352968642134845367800620096016829148673094126242811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2470780494943917574604340672117804040711658883699677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352968642134845367800620096016829148673094126242811 + (227956684925378046474117378079983796824240934580 : Int) * 7) * (2470780494943917574604340672117804040711658883699677 : Int) = (354564338929323014125938917663389035250863812784871 : Int) * 7 * 352968642134845367800620096016829148673094126242811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH4)) = N3.frac (354564338929323014125938917663389035250863812784871) (2470780494943917574604340672117804040711658883699677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2470780494943917574604340672117804040711658883699677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2470780494943917574604340672117804040711658883699677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354564338929323014125938917663389035250863812784871 : Int) * 2470780494943917574604340672117804040711658883699677 = (354564338929323014125938917663389035250863812784871 : Int) * 2470780494943917574604340672117804040711658883699677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH4)) = q11EdgeS002G022082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 3 2 q11EdgeS002G022082P05LogH4 q11EdgeS002G022082P05LogH3 q11EdgeS002G022082P05LogH4_exact hBridge32
theorem q11EdgeS002G022082P05LogH2_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 2 4 = q11EdgeS002G022082P05LogH2 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH2 = N3.frac (14054158640099554825151322316398785534676487876843309155435572616389274004832) (69980314206073234897500856998140044513550754568225708126404256056088711647385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P05LogH3 = N3.frac (354564338929323014125938917663389035250863812784871) (2470780494943917574604340672117804040711658883699677) := rfl
  have hInt19 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2470780494943917574604340672117804040711658883699677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13996062841214646979500171399628008902710150913645141625280851211217742329477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32770243651879697856201 : Int) * (354564338929323014125938917663389035250863812784871 : Int) * (13996062841214646979500171399628008902710150913645141625280851211217742329477 : Int) = (11619159776981569130230183354155326393267392639633506030944281034306335071 : Int) * 5664632236597097345267401 * 2470780494943917574604340672117804040711658883699677 := rfl
  have hBridge23 : ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH3) = N3.frac (11619159776981569130230183354155326393267392639633506030944281034306335071) (13996062841214646979500171399628008902710150913645141625280851211217742329477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13996062841214646979500171399628008902710150913645141625280851211217742329477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69980314206073234897500856998140044513550754568225708126404256056088711647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13996062841214646979500171399628008902710150913645141625280851211217742329477 + (11619159776981569130230183354155326393267392639633506030944281034306335071 : Int) * 5) * (69980314206073234897500856998140044513550754568225708126404256056088711647385 : Int) = (14054158640099554825151322316398785534676487876843309155435572616389274004832 : Int) * 5 * 13996062841214646979500171399628008902710150913645141625280851211217742329477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH3)) = N3.frac (14054158640099554825151322316398785534676487876843309155435572616389274004832) (69980314206073234897500856998140044513550754568225708126404256056088711647385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69980314206073234897500856998140044513550754568225708126404256056088711647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69980314206073234897500856998140044513550754568225708126404256056088711647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14054158640099554825151322316398785534676487876843309155435572616389274004832 : Int) * 69980314206073234897500856998140044513550754568225708126404256056088711647385 = (14054158640099554825151322316398785534676487876843309155435572616389274004832 : Int) * 69980314206073234897500856998140044513550754568225708126404256056088711647385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH3)) = q11EdgeS002G022082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 2 3 q11EdgeS002G022082P05LogH3 q11EdgeS002G022082P05LogH2 q11EdgeS002G022082P05LogH3_exact hBridge32
theorem q11EdgeS002G022082P05LogH1_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 1 5 = q11EdgeS002G022082P05LogH1 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH1 = N3.frac (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081) (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P05LogH2 = N3.frac (14054158640099554825151322316398785534676487876843309155435572616389274004832) (69980314206073234897500856998140044513550754568225708126404256056088711647385) := rfl
  have hInt19 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69980314206073234897500856998140044513550754568225708126404256056088711647385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (396412743778916253210608427821167586127575260328678225695158888628237368339985101385638337276047396385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32770243651879697856201 : Int) * (14054158640099554825151322316398785534676487876843309155435572616389274004832 : Int) * (396412743778916253210608427821167586127575260328678225695158888628237368339985101385638337276047396385 : Int) = (460558202958232643743245875146121998488999198246557797704081770847007414118357696220973488115163232 : Int) * 5664632236597097345267401 * 69980314206073234897500856998140044513550754568225708126404256056088711647385 := rfl
  have hBridge23 : ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH2) = N3.frac (460558202958232643743245875146121998488999198246557797704081770847007414118357696220973488115163232) (396412743778916253210608427821167586127575260328678225695158888628237368339985101385638337276047396385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (396412743778916253210608427821167586127575260328678225695158888628237368339985101385638337276047396385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 396412743778916253210608427821167586127575260328678225695158888628237368339985101385638337276047396385 + (460558202958232643743245875146121998488999198246557797704081770847007414118357696220973488115163232 : Int) * 3) * (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 : Int) = (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081 : Int) * 3 * 396412743778916253210608427821167586127575260328678225695158888628237368339985101385638337276047396385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH2)) = N3.frac (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081) (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081 : Int) * 1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 = (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081 : Int) * 1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH2)) = q11EdgeS002G022082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 1 4 q11EdgeS002G022082P05LogH2 q11EdgeS002G022082P05LogH1 q11EdgeS002G022082P05LogH2_exact hBridge32
theorem q11EdgeS002G022082P05LogH0_exact : hsum (q11EdgeS002G022082P05LogY ^ 2) 0 6 = q11EdgeS002G022082P05LogH0 := by
  have hBridge1 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt2 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge6 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge8 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P05LogH0 = N3.frac (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812) (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P05LogH1 = N3.frac (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081) (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155) := rfl
  have hInt19 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32770243651879697856201 : Int) * (397794418387790951141838165446605952123042257923417899088271133940778390582340174474301257740392886081 : Int) * (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) = (4345273337975227656545178898695916016426932511111278856895512349150649044323355124792404917861061233314372700339975637479427 : Int) * 5664632236597097345267401 * 1189238231336748759631825283463502758382725780986034677085476665884712105019955304156915011828142189155 := rfl
  have hBridge23 : ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH1) = N3.frac (4345273337975227656545178898695916016426932511111278856895512349150649044323355124792404917861061233314372700339975637479427) (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 + (4345273337975227656545178898695916016426932511111278856895512349150649044323355124792404917861061233314372700339975637479427 : Int) * 1) * (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) = (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812 : Int) * 1 * 2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH1)) = N3.frac (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812) (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812 : Int) * 2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 = (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812 : Int) * 2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P05LogY ^ 2) * q11EdgeS002G022082P05LogH1)) = q11EdgeS002G022082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 0 5 q11EdgeS002G022082P05LogH1 q11EdgeS002G022082P05LogH0 q11EdgeS002G022082P05LogH1_exact hBridge32
theorem q11EdgeS002G022082P05LogP0_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P05LogP0 := by
  have hBridge1 : q11EdgeS002G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P05LogP1_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P05LogP1 := by
  have hBridge1 : q11EdgeS002G022082P05LogP1 = N3.frac (32770243651879697856201) (5664632236597097345267401) := rfl
  have hBridge2 : q11EdgeS002G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt4 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge8 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge10 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32770243651879697856201 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 1 * 5664632236597097345267401 := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogP0 * (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32770243651879697856201 : Int) * 5664632236597097345267401 = (32770243651879697856201 : Int) * 5664632236597097345267401 := rfl
  have hBridge19 : (q11EdgeS002G022082P05LogP0 * (q11EdgeS002G022082P05LogY ^ 2)) = q11EdgeS002G022082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 0 q11EdgeS002G022082P05LogP0 q11EdgeS002G022082P05LogP1 q11EdgeS002G022082P05LogP0_exact hBridge19
theorem q11EdgeS002G022082P05LogP2_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P05LogP2 := by
  have hBridge1 : q11EdgeS002G022082P05LogP2 = N3.frac (1073888869003561635975712130777906635274152401) (32088058375895033436420008728802649879372193294801) := rfl
  have hBridge2 : q11EdgeS002G022082P05LogP1 = N3.frac (32770243651879697856201) (5664632236597097345267401) := rfl
  have hBridge3 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt4 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge8 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge10 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge9.trans hBridge8
  have hInt11 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32088058375895033436420008728802649879372193294801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32770243651879697856201 : Int) * (32770243651879697856201 : Int) * (32088058375895033436420008728802649879372193294801 : Int) = (1073888869003561635975712130777906635274152401 : Int) * 5664632236597097345267401 * 5664632236597097345267401 := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogP1 * (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (1073888869003561635975712130777906635274152401) (32088058375895033436420008728802649879372193294801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32088058375895033436420008728802649879372193294801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32088058375895033436420008728802649879372193294801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073888869003561635975712130777906635274152401 : Int) * 32088058375895033436420008728802649879372193294801 = (1073888869003561635975712130777906635274152401 : Int) * 32088058375895033436420008728802649879372193294801 := rfl
  have hBridge19 : (q11EdgeS002G022082P05LogP1 * (q11EdgeS002G022082P05LogY ^ 2)) = q11EdgeS002G022082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 1 q11EdgeS002G022082P05LogP1 q11EdgeS002G022082P05LogP2 q11EdgeS002G022082P05LogP1_exact hBridge19
theorem q11EdgeS002G022082P05LogP3_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P05LogP3 := by
  have hBridge1 : q11EdgeS002G022082P05LogP3 = N3.frac (35191599892288234133580803334029778924013199580781861124067056888601) (181767049885904506227274953241922193541690271605781060068582483262568082201) := rfl
  have hBridge2 : q11EdgeS002G022082P05LogP2 = N3.frac (1073888869003561635975712130777906635274152401) (32088058375895033436420008728802649879372193294801) := rfl
  have hBridge3 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt4 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge8 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge10 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge9.trans hBridge8
  have hInt11 : (32088058375895033436420008728802649879372193294801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181767049885904506227274953241922193541690271605781060068582483262568082201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1073888869003561635975712130777906635274152401 : Int) * (32770243651879697856201 : Int) * (181767049885904506227274953241922193541690271605781060068582483262568082201 : Int) = (35191599892288234133580803334029778924013199580781861124067056888601 : Int) * 32088058375895033436420008728802649879372193294801 * 5664632236597097345267401 := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogP2 * (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (35191599892288234133580803334029778924013199580781861124067056888601) (181767049885904506227274953241922193541690271605781060068582483262568082201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181767049885904506227274953241922193541690271605781060068582483262568082201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181767049885904506227274953241922193541690271605781060068582483262568082201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35191599892288234133580803334029778924013199580781861124067056888601 : Int) * 181767049885904506227274953241922193541690271605781060068582483262568082201 = (35191599892288234133580803334029778924013199580781861124067056888601 : Int) * 181767049885904506227274953241922193541690271605781060068582483262568082201 := rfl
  have hBridge19 : (q11EdgeS002G022082P05LogP2 * (q11EdgeS002G022082P05LogY ^ 2)) = q11EdgeS002G022082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 2 q11EdgeS002G022082P05LogP2 q11EdgeS002G022082P05LogP3 q11EdgeS002G022082P05LogP2_exact hBridge19
theorem q11EdgeS002G022082P05LogP4_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P05LogP4 := by
  have hBridge1 : q11EdgeS002G022082P05LogP4 = N3.frac (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801) (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601) := rfl
  have hBridge2 : q11EdgeS002G022082P05LogP3 = N3.frac (35191599892288234133580803334029778924013199580781861124067056888601) (181767049885904506227274953241922193541690271605781060068582483262568082201) := rfl
  have hBridge3 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt4 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge8 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge10 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge9.trans hBridge8
  have hInt11 : (181767049885904506227274953241922193541690271605781060068582483262568082201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35191599892288234133580803334029778924013199580781861124067056888601 : Int) * (32770243651879697856201 : Int) * (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 : Int) = (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801 : Int) * 181767049885904506227274953241922193541690271605781060068582483262568082201 * 5664632236597097345267401 := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogP3 * (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801) (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801 : Int) * 1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 = (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801 : Int) * 1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 := rfl
  have hBridge19 : (q11EdgeS002G022082P05LogP3 * (q11EdgeS002G022082P05LogY ^ 2)) = q11EdgeS002G022082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 3 q11EdgeS002G022082P05LogP3 q11EdgeS002G022082P05LogP4 q11EdgeS002G022082P05LogP3_exact hBridge19
theorem q11EdgeS002G022082P05LogP5_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P05LogP5 := by
  have hBridge1 : q11EdgeS002G022082P05LogP5 = N3.frac (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001) (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001) := rfl
  have hBridge2 : q11EdgeS002G022082P05LogP4 = N3.frac (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801) (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601) := rfl
  have hBridge3 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt4 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge8 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge10 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge9.trans hBridge8
  have hInt11 : (1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1153237302969748763459507108432155980386130554832061030267562749452201428553320808974064801 : Int) * (32770243651879697856201 : Int) * (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 : Int) = (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001 : Int) * 1029643490334847410936645267067967756175520156697865521286126983449967190493467795806852824093629601 * 5664632236597097345267401 := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogP4 * (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001) (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001 : Int) * 5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 = (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001 : Int) * 5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 := rfl
  have hBridge19 : (q11EdgeS002G022082P05LogP4 * (q11EdgeS002G022082P05LogY ^ 2)) = q11EdgeS002G022082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 4 q11EdgeS002G022082P05LogP4 q11EdgeS002G022082P05LogP5 q11EdgeS002G022082P05LogP4_exact hBridge19
theorem q11EdgeS002G022082P05LogP6_exact : (q11EdgeS002G022082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P05LogP6 := by
  have hBridge1 : q11EdgeS002G022082P05LogP6 = N3.frac (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201) (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401) := rfl
  have hBridge2 : q11EdgeS002G022082P05LogP5 = N3.frac (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001) (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001) := rfl
  have hBridge3 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hInt4 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge8 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge10 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge9.trans hBridge8
  have hInt11 : (5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37791867406755273243937524733659127128050163409140575801649583791388877916144938239066916853106716298648553681001 : Int) * (32770243651879697856201 : Int) * (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 : Int) = (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201 : Int) * 5832551707553128472783657982539462739345408916515752429797708825388275985819916414837627674492829456207024354185969993937001 * 5664632236597097345267401 := rfl
  have hBridge15 : (q11EdgeS002G022082P05LogP5 * (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201) (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201 : Int) * 33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 = (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201 : Int) * 33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 := rfl
  have hBridge19 : (q11EdgeS002G022082P05LogP5 * (q11EdgeS002G022082P05LogY ^ 2)) = q11EdgeS002G022082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05LogY ^ 2) 5 q11EdgeS002G022082P05LogP5 q11EdgeS002G022082P05LogP6 q11EdgeS002G022082P05LogP5_exact hBridge19
def q11EdgeS002G022082P05LogPositive : QI := ⟨((464851922345 : Rat) / 549755813888), ((929703844691 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P05LogPositive_exact : logPos q11EdgeS002G022082P05LogArgument q11EdgeS002G022082P05LogK = q11EdgeS002G022082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P05LogArgument q11EdgeS002G022082P05LogK q11EdgeS002G022082P05LogDown q11EdgeS002G022082P05LogUp q11EdgeS002G022082P05LogY q11EdgeS002G022082P05LogH0 q11EdgeS002G022082P05LogP6 q11EdgeS002G022082P05LogPositive
    q11EdgeS002G022082P05LogDown_exact q11EdgeS002G022082P05LogUp_exact q11EdgeS002G022082P05LogY_exact q11EdgeS002G022082P05LogH0_exact q11EdgeS002G022082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05LogDown = N3.frac (1280537160925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P05LogUp = N3.frac (640268580463) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082P05LogY = N3.frac (181025533149) (2380048788701) := rfl
  have hBridge7 : q11EdgeS002G022082P05LogH0 = N3.frac (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812) (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385) := rfl
  have hBridge8 : q11EdgeS002G022082P05LogP6 = N3.frac (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201) (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1280537160925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280537160924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2380048788701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2380048788700 rfl
  have hInt15 : (0 : Int) * 2380048788701 ≤ (181025533149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181025533149 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G022082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181025533149 : Int) * (2249877680745929689678253502176389070664409365369675964329013410123636903584991174837279059597600401873018749061938423303224812 : Int) * (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) = (407285306677067534085673962502657263356681341025234328920030358616801964478364536859378315084148958150119877247010446701874717283305292988 : Int) * 2380048788701 * 2245532407407954462021708323277693154647982432858564685472117897774486254540667819712486654679739340639704376361598447665745385 := rfl
  have hBridge21 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0) = N3.frac (407285306677067534085673962502657263356681341025234328920030358616801964478364536859378315084148958150119877247010446701874717283305292988) (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (407285306677067534085673962502657263356681341025234328920030358616801964478364536859378315084148958150119877247010446701874717283305292988 : Int) * (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) = (814570613354135068171347925005314526713362682050468657840060717233603928956729073718756630168297916300239754494020893403749434566610585976 : Int) * 1 * 5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) = N3.frac (814570613354135068171347925005314526713362682050468657840060717233603928956729073718756630168297916300239754494020893403749434566610585976) (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (78635051752253354382975648911447938574720954166436176328062095684411681251532743732301246844549764341802415797223506277613314659141195288766158308934354912073101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181025533149 : Int) * (1238448702978901252272468903281992292194366079108744120294700206747107760864271486231717366584969984193506681699751537921356846923737201 : Int) * (78635051752253354382975648911447938574720954166436176328062095684411681251532743732301246844549764341802415797223506277613314659141195288766158308934354912073101 : Int) = (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * 2380048788701 * 33039260424224897370294577278586206822930061374675569593582012487430862907942922737192754557003494248262849613984992268238257256727367956711093004401 := rfl
  have hBridge31 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) = N3.frac (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949) (78635051752253354382975648911447938574720954166436176328062095684411681251532743732301246844549764341802415797223506277613314659141195288766158308934354912073101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2380048788701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (181025533149 : Int) * (181025533149 : Int) * (5664632236597097345267401 : Int) = (32770243651879697856201 : Int) * 2380048788701 * 2380048788701 := rfl
  have hBridge36 : (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) = N3.frac (32770243651879697856201) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G022082P05LogY ^ 2) = (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogY) := pow_two q11EdgeS002G022082P05LogY
  have hBridge38 : (q11EdgeS002G022082P05LogY ^ 2) = N3.frac (32770243651879697856201) (5664632236597097345267401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5664632236597097345267401 - (32770243651879697856201 : Int) * 1) * (5664632236597097345267401 : Int) = (5631861992945217647411200 : Int) * 1 * 5664632236597097345267401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2)) = N3.frac (5631861992945217647411200) (5664632236597097345267401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78635051752253354382975648911447938574720954166436176328062095684411681251532743732301246844549764341802415797223506277613314659141195288766158308934354912073101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5664632236597097345267401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78180143172513406143808302928693762213451990588107521107885507548301755278733282784476015456853464513972352662663237717591449915613003262116020024221327635251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5631861992945217647411200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * 5664632236597097345267401 * (78180143172513406143808302928693762213451990588107521107885507548301755278733282784476015456853464513972352662663237717591449915613003262116020024221327635251200 : Int) = (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * 78635051752253354382975648911447938574720954166436176328062095684411681251532743732301246844549764341802415797223506277613314659141195288766158308934354912073101 * (5631861992945217647411200 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))) = N3.frac (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949) (78180143172513406143808302928693762213451990588107521107885507548301755278733282784476015456853464513972352662663237717591449915613003262116020024221327635251200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78180143172513406143808302928693762213451990588107521107885507548301755278733282784476015456853464513972352662663237717591449915613003262116020024221327635251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * (39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 : Int) = (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * 1 * 78180143172513406143808302928693762213451990588107521107885507548301755278733282784476015456853464513972352662663237717591449915613003262116020024221327635251200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2)))) = N3.frac (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949) (39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G022082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G022082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G022082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G022082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((640268580463 : Int) * 1099511627776 - (1280537160925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G022082P05LogUp - q11EdgeS002G022082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280537160925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1280537160925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1280537160925 : Int) = (1 : Int) * 1099511627776 * (1280537160925 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G022082P05LogUp - q11EdgeS002G022082P05LogDown) / q11EdgeS002G022082P05LogDown) = N3.frac (1) (1280537160925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((814570613354135068171347925005314526713362682050468657840060717233603928956729073718756630168297916300239754494020893403749434566610585976 : Int) * 39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 - (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * 5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885) * (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) = (41704993435627771075719559673574379518222510103190663253540117932468461359944731434606067967661867564078938974607564188231262972336479624065560628860483246762277 : Int) * 5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 * 39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) = N3.frac (41704993435627771075719559673574379518222510103190663253540117932468461359944731434606067967661867564078938974607564188231262972336479624065560628860483246762277) (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G022082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41704993435627771075719559673574379518222510103190663253540117932468461359944731434606067967661867564078938974607564188231262972336479624065560628860483246762277 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200) * (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 : Int) = (4413055492228119089411311829431961235469306272400461184910359449913922453714613851887402238237300319006057171586813733025917515962944817870500885027390264734686594598683001553 : Int) * 273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogK : Rat) * L2.lo)) = N3.frac (4413055492228119089411311829431961235469306272400461184910359449913922453714613851887402238237300319006057171586813733025917515962944817870500885027390264734686594598683001553) (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((814570613354135068171347925005314526713362682050468657840060717233603928956729073718756630168297916300239754494020893403749434566610585976 : Int) * 39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 + (224190836734443143690847431031145970585393710604741115124167095925515709424210342820575249239926468798791649838591363693046314447851107354589975949 : Int) * 5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885) * (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) = (41704993435630909747433841877586051382256946146778858765488584308080199699287688654538006912461355617568297945170747271329003251428182272467830544363447506425563 : Int) * 5344476686240142456486935002383803314773490057378553940511369254907228553782090805450314512555141290775944823426151002939019244499530894885 * 39090071586256703071904151464346881106725995294053760553942753774150877639366641392238007728426732256986176331331618858795724957806501631058010012110663817625600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) = N3.frac (41704993435630909747433841877586051382256946146778858765488584308080199699287688654538006912461355617568297945170747271329003251428182272467830544363447506425563) (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280537160925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((41704993435630909747433841877586051382256946146778858765488584308080199699287688654538006912461355617568297945170747271329003251428182272467830544363447506425563 : Int) * 1280537160925 + (1 : Int) * 273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200) * (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) = (41704993435844593902375615748624817824255059820339746931369342325628006051262148550648472840559439917291594650246337410489354094576104309180000324316298717419227 : Int) * 273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 * 1280537160925 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogUp - q11EdgeS002G022082P05LogDown) / q11EdgeS002G022082P05LogDown)) = N3.frac (41704993435844593902375615748624817824255059820339746931369342325628006051262148550648472840559439917291594650246337410489354094576104309180000324316298717419227) (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G022082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((41704993435844593902375615748624817824255059820339746931369342325628006051262148550648472840559439917291594650246337410489354094576104309180000324316298717419227 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200) * (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 : Int) = (4413055492232254656636380619412930382723027104794098114338008115536975451593547117429651174249056049500715102528162006266140339231052156148813754483880990863729335803608055087 : Int) * 273630501103796921503329060250428167747081967058376323877599276419056143475566489745666054098987125798903234319321332011570074704645511417406070084774646723379200 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogUp - q11EdgeS002G022082P05LogDown) / q11EdgeS002G022082P05LogDown)) + ((q11EdgeS002G022082P05LogK : Rat) * L2.hi)) = N3.frac (4413055492232254656636380619412930382723027104794098114338008115536975451593547117429651174249056049500715102528162006266140339231052156148813754483880990863729335803608055087) (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929703844690 : Int) * 5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 ≤ (4413055492228119089411311829431961235469306272400461184910359449913922453714613851887402238237300319006057171586813733025917515962944817870500885027390264734686594598683001553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121134244348947141897184074494362689531223551818779148511472440091894518858523344134559304256433229004407362835815926363714704069570048830433919740129436404156503360565936128 rfl
  have hInt114 : (4413055492228119089411311829431961235469306272400461184910359449913922453714613851887402238237300319006057171586813733025917515962944817870500885027390264734686594598683001553 : Int) * 1099511627776 < ((929703844690 : Int)+1) * 5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5097953377412316161923026577865183356670138429732893288729114344634365541939482518018800187072514330331362945073602790287631020124871010614109348173205347595843496639434063871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogK : Rat) * L2.lo))) = N3.frac (929703844690) 1099511627776 := root129_rdn_cert (929703844690 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929703844691 : Int)-1) * 5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 < (4413055492232254656636380619412930382723027104794098114338008115536975451593547117429651174249056049500715102528162006266140339231052156148813754483880990863729335803608055087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668238495761407767447251233467595187340634211559199507948807368674484693691902278224168012133736550634443257320034214826782281148026463945944614532129247308409702612847296511 rfl
  have hInt118 : (4413055492232254656636380619412930382723027104794098114338008115536975451593547117429651174249056049500715102528162006266140339231052156148813754483880990863729335803608055087 : Int) * 1099511627776 ≤ (929703844691 : Int) * 5219087621761263303820210652359546046201361981551672437240586784726260060798005862153359491328947559335770307909418716651345724194441059444543267913334784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550849125999855536372959418891950858860727769992472929291779416051775367106103583929191479195211008701327050589384501824563443046414595498598653381205536691590297387152703488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogUp - q11EdgeS002G022082P05LogDown) / q11EdgeS002G022082P05LogDown)) + ((q11EdgeS002G022082P05LogK : Rat) * L2.hi))) = N3.frac (929703844691) 1099511627776 := root129_rup_cert (929703844691 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G022082P05LogPositive.lo = N3.frac (464851922345) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G022082P05LogPositive.hi = N3.frac (929703844691) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929703844690 : Int) * 549755813888 = (464851922345 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogK : Rat) * L2.lo))) = q11EdgeS002G022082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929703844691 : Int) * 1099511627776 = (929703844691 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P05LogY * q11EdgeS002G022082P05LogP6) / ((1 : Rat) - (q11EdgeS002G022082P05LogY ^ 2))))) + ((q11EdgeS002G022082P05LogUp - q11EdgeS002G022082P05LogDown) / q11EdgeS002G022082P05LogDown)) + ((q11EdgeS002G022082P05LogK : Rat) * L2.hi))) = q11EdgeS002G022082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G022082P05LogValue : QI := ⟨((464851922345 : Rat) / 549755813888), ((929703844691 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G022082P05LogValue_exact : logI q11EdgeS002G022082P05LogArgument = q11EdgeS002G022082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P05LogArgument q11EdgeS002G022082P05LogK q11EdgeS002G022082P05LogPositive q11EdgeS002G022082P05LogValue q11EdgeS002G022082P05LogK_exact q11EdgeS002G022082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05LogArgument = N3.frac (14739280188566476531912254281756644355261449) (6327817125065737354199055325269312006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6327817125065737354199055325269312006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6327817125065737354199055325269312006249999 rfl
  have hInt7 : (0 : Int) * 6327817125065737354199055325269312006250000 < (14739280188566476531912254281756644355261449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14739280188566476531912254281756644355261448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P05LogPositive.lo = N3.frac (464851922345) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082P05LogPositive.hi = N3.frac (929703844691) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G022082P05LogValue.lo = N3.frac (464851922345) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082P05LogValue.hi = N3.frac (929703844691) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (464851922345 : Int) * 549755813888 = (464851922345 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082P05LogPositive.lo = q11EdgeS002G022082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929703844691 : Int) * 1099511627776 = (929703844691 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G022082P05LogPositive.hi = q11EdgeS002G022082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P05AtanMagnitude : Rat := ((3812593734709198031357 : Rat) / 451009093725000000000)
def q11EdgeS002G022082P05AtanReduced : Rat := ((451009093725000000000 : Rat) / 3812593734709198031357)
def q11EdgeS002G022082P05AtanRatio : Rat := ((451009093725000000000 : Rat) / 3812593734709198031357)
def q11EdgeS002G022082P05AtanDown : Rat := ((130066242901 : Rat) / 1099511627776)
def q11EdgeS002G022082P05AtanUp : Rat := ((65033121451 : Rat) / 549755813888)
def q11EdgeS002G022082P05AtanIndex : Nat := 0
theorem q11EdgeS002G022082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P05AtanArgument = q11EdgeS002G022082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P05AtanArgument = N3.frac (3812593734709198031357) (451009093725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt5 : (0 : Int) * 451009093725000000000 ≤ (3812593734709198031357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812593734709198031357 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P05AtanMagnitude = N3.frac (3812593734709198031357) (451009093725000000000) := rfl
  have hInt8 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3812593734709198031357 : Int) * 451009093725000000000 = (3812593734709198031357 : Int) * 451009093725000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P05AtanArgument = q11EdgeS002G022082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P05AtanMagnitude = q11EdgeS002G022082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P05AtanMagnitude = N3.frac (3812593734709198031357) (451009093725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt5 : (1 : Int) * 451009093725000000000 < (3812593734709198031357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3361584640984198031356 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (451009093725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 451009093725000000000 * (3812593734709198031357 : Int) = (451009093725000000000 : Int) * 1 * (3812593734709198031357 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P05AtanMagnitude) = N3.frac (451009093725000000000) (3812593734709198031357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P05AtanReduced = N3.frac (451009093725000000000) (3812593734709198031357) := rfl
  have hInt14 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (451009093725000000000 : Int) * 3812593734709198031357 = (451009093725000000000 : Int) * 3812593734709198031357 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P05AtanMagnitude) = q11EdgeS002G022082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P05AtanIndex_exact : atIdx q11EdgeS002G022082P05AtanReduced = q11EdgeS002G022082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P05AtanReduced = N3.frac (451009093725000000000) (3812593734709198031357) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3812593734709198031357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3812593734709198031356 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (451009093725000000000 : Int) * 8 < (1 : Int) * 3812593734709198031357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204520984909198031356 rfl
  have hBridge13 : q11EdgeS002G022082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082P05AtanIndex]
theorem q11EdgeS002G022082P05AtanRatio_exact : (q11EdgeS002G022082P05AtanReduced - (q11EdgeS002G022082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P05AtanReduced * ((q11EdgeS002G022082P05AtanIndex : Rat) / 4)) = q11EdgeS002G022082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P05AtanReduced = N3.frac (451009093725000000000) (3812593734709198031357) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((451009093725000000000 : Int) * 1 - (0 : Int) * 3812593734709198031357) * (3812593734709198031357 : Int) = (451009093725000000000 : Int) * 3812593734709198031357 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082P05AtanReduced - ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (451009093725000000000) (3812593734709198031357) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (451009093725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3812593734709198031357 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082P05AtanReduced * ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P05AtanReduced * ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (451009093725000000000 : Int) * 1 * (3812593734709198031357 : Int) = (451009093725000000000 : Int) * 3812593734709198031357 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P05AtanReduced - ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P05AtanReduced * ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (451009093725000000000) (3812593734709198031357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P05AtanRatio = N3.frac (451009093725000000000) (3812593734709198031357) := rfl
  have hInt35 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3812593734709198031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (451009093725000000000 : Int) * 3812593734709198031357 = (451009093725000000000 : Int) * 3812593734709198031357 := rfl
  have hBridge38 : ((q11EdgeS002G022082P05AtanReduced - ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P05AtanReduced * ((q11EdgeS002G022082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P05AtanDown_exact : rdn q11EdgeS002G022082P05AtanRatio = q11EdgeS002G022082P05AtanDown := by
  have hBridge1 : q11EdgeS002G022082P05AtanRatio = N3.frac (451009093725000000000) (3812593734709198031357) := rfl
  have hInt2 : 0 < (3812593734709198031357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130066242901 : Int) * 3812593734709198031357 ≤ (451009093725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1835991560209423353343 rfl
  have hInt4 : (451009093725000000000 : Int) * 1099511627776 < ((130066242901 : Int)+1) * 3812593734709198031357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1976602174499774678013 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P05AtanRatio) = N3.frac (130066242901) 1099511627776 := root129_rdn_cert (130066242901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130066242901 : Int) * 1099511627776 = (130066242901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P05AtanRatio) = q11EdgeS002G022082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P05AtanUp_exact : rup q11EdgeS002G022082P05AtanRatio = q11EdgeS002G022082P05AtanUp := by
  have hBridge1 : q11EdgeS002G022082P05AtanRatio = N3.frac (451009093725000000000) (3812593734709198031357) := rfl
  have hInt2 : 0 < (3812593734709198031357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130066242902 : Int)-1) * 3812593734709198031357 < (451009093725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835991560209423353342 rfl
  have hInt4 : (451009093725000000000 : Int) * 1099511627776 ≤ (130066242902 : Int) * 3812593734709198031357 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1976602174499774678014 rfl
  have hBridge5 : (rup q11EdgeS002G022082P05AtanRatio) = N3.frac (130066242902) 1099511627776 := root129_rup_cert (130066242902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P05AtanUp = N3.frac (65033121451) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130066242902 : Int) * 549755813888 = (65033121451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P05AtanRatio) = q11EdgeS002G022082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P05AtanH0 : Rat := ((1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G022082P05AtanH1 : Rat := ((349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G022082P05AtanH2 : Rat := ((173188291450580333218828121864632808862382484070832169395719659990603228299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G022082P05AtanH3 : Rat := ((143131913394520137838869293874569844277190362088335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082P05AtanH4 : Rat := ((13145928967879483525705727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P05AtanP1 : Rat := ((16917227542381932895801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082P05AtanP2 : Rat := ((286192587720725853172226859439178937523431601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082P05AtanP3 : Rat := ((4841585127414620771301602835344355542151011753232485432660683607401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082P05AtanP4 : Rat := ((81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082P05AtanP5 : Rat := ((1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082P05AtanP6 : Rat := ((23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082P05AtanH6_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 6 0 = q11EdgeS002G022082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P05AtanH5_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 5 1 = q11EdgeS002G022082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16917227542381932895801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH6)) = q11EdgeS002G022082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P05AtanDown ^ 2) 5 0 q11EdgeS002G022082P05AtanH6 q11EdgeS002G022082P05AtanH5 q11EdgeS002G022082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee5116b67f407f35 : q11EdgeS002G022082P05AtanH4 = N3.frac (13145928967879483525705727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanH4_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 4 2 = q11EdgeS002G022082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH4 = N3.frac (13145928967879483525705727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee5116b67f407f35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16917227542381932895801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16917227542381932895801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH5) = N3.frac (-16917227542381932895801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16917227542381932895801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145928967879483525705727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH5)) = N3.frac (13145928967879483525705727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145928967879483525705727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145928967879483525705727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH5)) = q11EdgeS002G022082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P05AtanDown ^ 2) 4 1 q11EdgeS002G022082P05AtanH5 q11EdgeS002G022082P05AtanH4 q11EdgeS002G022082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b97e204724aced0 : q11EdgeS002G022082P05AtanH3 = N3.frac (143131913394520137838869293874569844277190362088335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanH3_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 3 3 = q11EdgeS002G022082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH3 = N3.frac (143131913394520137838869293874569844277190362088335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b97e204724aced0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P05AtanH4 = N3.frac (13145928967879483525705727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee5116b67f407f35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16917227542381932895801 : Int) * (13145928967879483525705727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-222392671605607294756500652048882095535279952327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH4) = N3.frac (-222392671605607294756500652048882095535279952327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-222392671605607294756500652048882095535279952327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143131913394520137838869293874569844277190362088335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH4)) = N3.frac (143131913394520137838869293874569844277190362088335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143131913394520137838869293874569844277190362088335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143131913394520137838869293874569844277190362088335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH4)) = q11EdgeS002G022082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P05AtanDown ^ 2) 3 2 q11EdgeS002G022082P05AtanH4 q11EdgeS002G022082P05AtanH3 q11EdgeS002G022082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_884be98c604e6253 : q11EdgeS002G022082P05AtanH2 = N3.frac (173188291450580333218828121864632808862382484070832169395719659990603228299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanH2_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 2 4 = q11EdgeS002G022082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH2 = N3.frac (173188291450580333218828121864632808862382484070832169395719659990603228299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_884be98c604e6253
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P05AtanH3 = N3.frac (143131913394520137838869293874569844277190362088335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1b97e204724aced0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16917227542381932895801 : Int) * (143131913394520137838869293874569844277190362088335 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-345913592495943081983666141783224840907684343970821491663870787473225905 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH3) = N3.frac (-345913592495943081983666141783224840907684343970821491663870787473225905) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-345913592495943081983666141783224840907684343970821491663870787473225905 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173188291450580333218828121864632808862382484070832169395719659990603228299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH3)) = N3.frac (173188291450580333218828121864632808862382484070832169395719659990603228299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173188291450580333218828121864632808862382484070832169395719659990603228299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173188291450580333218828121864632808862382484070832169395719659990603228299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH3)) = q11EdgeS002G022082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P05AtanDown ^ 2) 2 3 q11EdgeS002G022082P05AtanH3 q11EdgeS002G022082P05AtanH2 q11EdgeS002G022082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d466a051e687d616 : q11EdgeS002G022082P05AtanH1 = N3.frac (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanH1_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 1 5 = q11EdgeS002G022082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH1 = N3.frac (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d466a051e687d616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P05AtanH2 = N3.frac (173188291450580333218828121864632808862382484070832169395719659990603228299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_884be98c604e6253
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16917227542381932895801 : Int) * (173188291450580333218828121864632808862382484070832169395719659990603228299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2929865734145827050685644333720745089802971979675820533598110814161082573008554822491056181472499 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH2) = N3.frac (-2929865734145827050685644333720745089802971979675820533598110814161082573008554822491056181472499) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2929865734145827050685644333720745089802971979675820533598110814161082573008554822491056181472499 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH2)) = N3.frac (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH2)) = q11EdgeS002G022082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P05AtanDown ^ 2) 1 4 q11EdgeS002G022082P05AtanH2 q11EdgeS002G022082P05AtanH1 q11EdgeS002G022082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f9ba80cec254718 : q11EdgeS002G022082P05AtanH0 = N3.frac (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanH0_exact : hsum (-q11EdgeS002G022082P05AtanDown ^ 2) 0 6 = q11EdgeS002G022082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge8 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (-16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P05AtanH0 = N3.frac (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f9ba80cec254718
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P05AtanH1 = N3.frac (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d466a051e687d616
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16917227542381932895801 : Int) * (349507995192804336544492937184255353819643274209171886507663754476505172180797135931297688163062541 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5912706282558401723117122772932389357776598737454635109435069578113089229248853008720833026443856558701599378568799290341 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH1) = N3.frac (-5912706282558401723117122772932389357776598737454635109435069578113089229248853008720833026443856558701599378568799290341) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5912706282558401723117122772932389357776598737454635109435069578113089229248853008720833026443856558701599378568799290341 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH1)) = N3.frac (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P05AtanDown ^ 2)) * q11EdgeS002G022082P05AtanH1)) = q11EdgeS002G022082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P05AtanDown ^ 2) 0 5 q11EdgeS002G022082P05AtanH1 q11EdgeS002G022082P05AtanH0 q11EdgeS002G022082P05AtanH1_exact hBridge33
theorem q11EdgeS002G022082P05AtanP0_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6bf08190f1e56ca : q11EdgeS002G022082P05AtanP1 = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanP1_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP1 = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6bf08190f1e56ca
  have hBridge2 : q11EdgeS002G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge10 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16917227542381932895801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05AtanP0 * (q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16917227542381932895801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16917227542381932895801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P05AtanP0 * (q11EdgeS002G022082P05AtanDown ^ 2)) = q11EdgeS002G022082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05AtanDown ^ 2) 0 q11EdgeS002G022082P05AtanP0 q11EdgeS002G022082P05AtanP1 q11EdgeS002G022082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e841dd709e1bd7b9 : q11EdgeS002G022082P05AtanP2 = N3.frac (286192587720725853172226859439178937523431601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanP2_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP2 = N3.frac (286192587720725853172226859439178937523431601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e841dd709e1bd7b9
  have hBridge2 : q11EdgeS002G022082P05AtanP1 = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6bf08190f1e56ca
  have hBridge3 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge10 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16917227542381932895801 : Int) * (16917227542381932895801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (286192587720725853172226859439178937523431601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05AtanP1 * (q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (286192587720725853172226859439178937523431601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286192587720725853172226859439178937523431601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (286192587720725853172226859439178937523431601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P05AtanP1 * (q11EdgeS002G022082P05AtanDown ^ 2)) = q11EdgeS002G022082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05AtanDown ^ 2) 1 q11EdgeS002G022082P05AtanP1 q11EdgeS002G022082P05AtanP2 q11EdgeS002G022082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2e5cd1faa25124f : q11EdgeS002G022082P05AtanP3 = N3.frac (4841585127414620771301602835344355542151011753232485432660683607401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanP3_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP3 = N3.frac (4841585127414620771301602835344355542151011753232485432660683607401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2e5cd1faa25124f
  have hBridge2 : q11EdgeS002G022082P05AtanP2 = N3.frac (286192587720725853172226859439178937523431601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e841dd709e1bd7b9
  have hBridge3 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge10 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286192587720725853172226859439178937523431601 : Int) * (16917227542381932895801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4841585127414620771301602835344355542151011753232485432660683607401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05AtanP2 * (q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (4841585127414620771301602835344355542151011753232485432660683607401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4841585127414620771301602835344355542151011753232485432660683607401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4841585127414620771301602835344355542151011753232485432660683607401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P05AtanP2 * (q11EdgeS002G022082P05AtanDown ^ 2)) = q11EdgeS002G022082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05AtanDown ^ 2) 2 q11EdgeS002G022082P05AtanP2 q11EdgeS002G022082P05AtanP3 q11EdgeS002G022082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2c3bacf4f577b03 : q11EdgeS002G022082P05AtanP4 = N3.frac (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanP4_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP4 = N3.frac (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2c3bacf4f577b03
  have hBridge2 : q11EdgeS002G022082P05AtanP3 = N3.frac (4841585127414620771301602835344355542151011753232485432660683607401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2e5cd1faa25124f
  have hBridge3 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge10 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4841585127414620771301602835344355542151011753232485432660683607401 : Int) * (16917227542381932895801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05AtanP3 * (q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P05AtanP3 * (q11EdgeS002G022082P05AtanDown ^ 2)) = q11EdgeS002G022082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05AtanDown ^ 2) 3 q11EdgeS002G022082P05AtanP3 q11EdgeS002G022082P05AtanP4 q11EdgeS002G022082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f3acc10cf95d1187 : q11EdgeS002G022082P05AtanP5 = N3.frac (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanP5_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP5 = N3.frac (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3acc10cf95d1187
  have hBridge2 : q11EdgeS002G022082P05AtanP4 = N3.frac (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2c3bacf4f577b03
  have hBridge3 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge10 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81906197266285362393729278338402287958773299860184169325875172247352755512756914925423201 : Int) * (16917227542381932895801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05AtanP4 * (q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P05AtanP4 * (q11EdgeS002G022082P05AtanDown ^ 2)) = q11EdgeS002G022082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05AtanDown ^ 2) 4 q11EdgeS002G022082P05AtanP4 q11EdgeS002G022082P05AtanP5 q11EdgeS002G022082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02a7567812121b9f : q11EdgeS002G022082P05AtanP6 = N3.frac (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanP6_exact : (q11EdgeS002G022082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P05AtanP6 = N3.frac (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02a7567812121b9f
  have hBridge2 : q11EdgeS002G022082P05AtanP5 = N3.frac (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3acc10cf95d1187
  have hBridge3 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130066242901 : Int) * (130066242901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16917227542381932895801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P05AtanDown ^ 2) = (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanDown) := pow_two q11EdgeS002G022082P05AtanDown
  have hBridge10 : (q11EdgeS002G022082P05AtanDown ^ 2) = N3.frac (16917227542381932895801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1385625776284970511824608313963658910531398556392710538231367685408719294725084720496664267077455823113360879001 : Int) * (16917227542381932895801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P05AtanP5 * (q11EdgeS002G022082P05AtanDown ^ 2)) = N3.frac (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P05AtanP5 * (q11EdgeS002G022082P05AtanDown ^ 2)) = q11EdgeS002G022082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P05AtanDown ^ 2) 5 q11EdgeS002G022082P05AtanP5 q11EdgeS002G022082P05AtanP6 q11EdgeS002G022082P05AtanP5_exact hBridge19
def q11EdgeS002G022082P05AtanSeries : QI := ⟨((2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Rat) / (6435 * 2 ^ 520)), ((2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G022082P05AtanShifted : QI := ⟨((2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Rat) / (6435 * 2 ^ 520)), ((2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G022082P05AtanPositive : QI := ⟨((612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401 : Rat) / (122737884521484375 * 2 ^ 520)), ((612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G022082P05AtanValue : QI := ⟨((798822119073 : Rat) / 549755813888), ((1597644238149 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0b8f0133458ec0cd : q11EdgeS002G022082P05AtanSeries.lo = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b419756b228b1d4 : q11EdgeS002G022082P05AtanSeries.hi = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanSeries_exact : atser q11EdgeS002G022082P05AtanRatio = q11EdgeS002G022082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P05AtanRatio q11EdgeS002G022082P05AtanDown q11EdgeS002G022082P05AtanUp q11EdgeS002G022082P05AtanH0 q11EdgeS002G022082P05AtanP6 q11EdgeS002G022082P05AtanSeries
    q11EdgeS002G022082P05AtanDown_exact q11EdgeS002G022082P05AtanUp_exact q11EdgeS002G022082P05AtanH0_exact q11EdgeS002G022082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05AtanDown = N3.frac (130066242901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P05AtanUp = N3.frac (65033121451) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082P05AtanH0 = N3.frac (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f9ba80cec254718
  have hBridge7 : q11EdgeS002G022082P05AtanP6 = N3.frac (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02a7567812121b9f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130066242901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130066242901 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (130066242901 : Int) * (1272300983370461350156562867368558488435427768713011003741741311909507483669087538332953616847224370002070470747941209930779 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (165483408746243587637895920286435975047067747619266937371759145347528404502180830465846093741617570716335995721221136556524534810149879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanH0) = N3.frac (165483408746243587637895920286435975047067747619266937371759145347528404502180830465846093741617570716335995721221136556524534810149879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130066242901 : Int) * (23440946546002449648530127821723259473900209945962496711778876312359453160690945486358634649624329180547402820106382593552398701974801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) = N3.frac (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) / (13 : Rat)) = N3.frac (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((165483408746243587637895920286435975047067747619266937371759145347528404502180830465846093741617570716335995721221136556524534810149879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanH0) - ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) / (13 : Rat))) = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((165483408746243587637895920286435975047067747619266937371759145347528404502180830465846093741617570716335995721221136556524534810149879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3048875847281711586526741682876835491133754176666454181550645114244179783221960700620071756336753027596260779344649165073424646042251575247137701 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2600743152166787096495235544389859571812153347942864715489945147486145719398237351367439242678430193592488530828144248250122624960709395087007806450557843547147 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanH0) + ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) / (13 : Rat))) = N3.frac (2600743152166787096495235544389859571812153347942864715489945147486145719398237351367439242678430193592488530828144248250122624960709395087007806450557843547147) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65033121451 : Int) * 1099511627776 - (130066242901 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082P05AtanUp - q11EdgeS002G022082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2600743152166787096495235544389859571812153347942864715489945147486145719398237351367439242678430193592488530828144248250122624960709395087007806450557843547147 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanH0) + ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P05AtanUp - q11EdgeS002G022082P05AtanDown)) = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082P05AtanSeries.lo = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b8f0133458ec0cd
  have hBridge52 : q11EdgeS002G022082P05AtanSeries.hi = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b419756b228b1d4
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanH0) - ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) / (13 : Rat))) = q11EdgeS002G022082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanH0) + ((q11EdgeS002G022082P05AtanDown * q11EdgeS002G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P05AtanUp - q11EdgeS002G022082P05AtanDown)) = q11EdgeS002G022082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d42bd7d713949b5 : q11EdgeS002G022082P05AtanShifted.lo = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20916727910a4dc8 : q11EdgeS002G022082P05AtanShifted.hi = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanShifted_exact : atanS q11EdgeS002G022082P05AtanReduced = q11EdgeS002G022082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P05AtanReduced q11EdgeS002G022082P05AtanRatio q11EdgeS002G022082P05AtanIndex q11EdgeS002G022082P05AtanSeries q11EdgeS002G022082P05AtanShifted
    q11EdgeS002G022082P05AtanIndex_exact q11EdgeS002G022082P05AtanRatio_exact q11EdgeS002G022082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05AtanSeries.lo = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b8f0133458ec0cd
  have hBridge5 : q11EdgeS002G022082P05AtanSeries.hi = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b419756b228b1d4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082P05AtanSeries.lo) = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082P05AtanSeries.hi) = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082P05AtanShifted.lo = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d42bd7d713949b5
  have hBridge17 : q11EdgeS002G022082P05AtanShifted.hi = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20916727910a4dc8
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082P05AtanSeries.lo) = q11EdgeS002G022082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082P05AtanSeries.hi) = q11EdgeS002G022082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f5f6b6e3a436a54b : q11EdgeS002G022082P05AtanPositive.lo = N3.frac (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d8334b330d5e043 : q11EdgeS002G022082P05AtanPositive.hi = N3.frac (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P05AtanPositive_exact : atanP q11EdgeS002G022082P05AtanMagnitude = q11EdgeS002G022082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P05AtanMagnitude q11EdgeS002G022082P05AtanReduced q11EdgeS002G022082P05AtanShifted q11EdgeS002G022082P05AtanPositive
    q11EdgeS002G022082P05AtanReduced_exact q11EdgeS002G022082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05AtanMagnitude = N3.frac (3812593734709198031357) (451009093725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt7 : (1 : Int) * 451009093725000000000 < (3812593734709198031357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3361584640984198031356 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P05AtanShifted.lo = N3.frac (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d42bd7d713949b5
  have hBridge24 : q11EdgeS002G022082P05AtanShifted.hi = N3.frac (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20916727910a4dc8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2600743152186875548416518954398800149985872373120356944537994236841924394433426618506744434443904363365702101662557734551888876579041602810504026566503820829707 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P05AtanShifted.hi) = N3.frac (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2600743152163768709406426649919198097546105280806642298855045357846410580735135613382049501584816322553715145330823950078571422287286704687425977391063177223157 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P05AtanShifted.lo) = N3.frac (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P05AtanPositive.lo = N3.frac (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5f6b6e3a436a54b
  have hBridge46 : q11EdgeS002G022082P05AtanPositive.hi = N3.frac (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d8334b330d5e043
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P05AtanShifted.hi) = q11EdgeS002G022082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P05AtanShifted.lo) = q11EdgeS002G022082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P05AtanValue_exact : atanI q11EdgeS002G022082P05AtanArgument = q11EdgeS002G022082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P05AtanArgument q11EdgeS002G022082P05AtanMagnitude q11EdgeS002G022082P05AtanPositive q11EdgeS002G022082P05AtanValue
    q11EdgeS002G022082P05AtanMagnitude_exact q11EdgeS002G022082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05AtanArgument = N3.frac (3812593734709198031357) (451009093725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (451009093725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451009093724999999999 rfl
  have hInt7 : (0 : Int) * 451009093725000000000 ≤ (3812593734709198031357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812593734709198031357 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P05AtanPositive.lo = N3.frac (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5f6b6e3a436a54b
  have hBridge10 : q11EdgeS002G022082P05AtanPositive.hi = N3.frac (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d8334b330d5e043
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1597644238146 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 401834172857451646382733194566857634895251065249616266210128576727195423008893607189313326271596313048269117623514831356165911826847514040520433527968031588587535535676850176 rfl
  have hInt13 : (612148274714098825317158625026523806636895487134585624727171305933917430576950593325233472717956107687718586740050571772384052173739158622366944073532525991423578076854562401 : Int) * 1099511627776 < ((1597644238146 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19451198378781812287964319414854375995030766076126172196371022346776996588388008024163534610747551977049998623702149782720349090607936045442947972784659611412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P05AtanPositive.lo) = N3.frac (1597644238146) 1099511627776 := root129_rdn_cert (1597644238146 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1597644238149 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43848969137956515712239699255923208670343829777127540730953915549503332387546641645063589796551422653995594147726612901153627887457999077699102213999688803696921888300204031 rfl
  have hInt17 : (612148274714539553297210232861090938370399561639799105849489019087500370477767023150526867928641796327369096279671446837739633623271960182325406772609866787205377101057544607 : Int) * 1099511627776 ≤ (1597644238149 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 377436402098276942958457814725788802219938001548614897675545683524469087209734973568413271085792442371323522099490368237732633029997451008264279286753002396303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G022082P05AtanPositive.hi) = N3.frac (1597644238149) 1099511627776 := root129_rup_cert (1597644238149 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P05AtanValue.lo = N3.frac (798822119073) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G022082P05AtanValue.hi = N3.frac (1597644238149) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1597644238146 : Int) * 549755813888 = (798822119073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P05AtanPositive.lo) = q11EdgeS002G022082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1597644238149 : Int) * 1099511627776 = (1597644238149 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P05AtanPositive.hi) = q11EdgeS002G022082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P05 : EV := ⟨⟨((-168866747701 : Rat) / 274877906944), ((-337733495401 : Rat) / 549755813888)⟩, ⟨((464851922345 : Rat) / 1099511627776), ((929703844691 : Rat) / 2199023255552)⟩, ⟨((798822119073 : Rat) / 549755813888), ((1597644238149 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082P05AtU_exact : edge q11EdgeS002G022082P05U q11EdgeS002G022082Y = q11EdgeS002G022082P05 := by
  refine q11Edge082_exact q11EdgeS002G022082P05U q11EdgeS002G022082Y q11EdgeS002G022082P05LogArgument q11EdgeS002G022082P05AtanArgument q11EdgeS002G022082P05LogValue q11EdgeS002G022082P05AtanValue q11EdgeS002G022082P05
    q11EdgeS002G022082P05LogArgument_exact q11EdgeS002G022082P05AtanArgument_exact q11EdgeS002G022082P05LogValue_exact q11EdgeS002G022082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P05U = N3.frac (3812593734709198031357) (2515515280229030402500) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (2515515280229030402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515515280229030402499 rfl
  have hInt18 : (0 : Int) * 2515515280229030402500 ≤ (3812593734709198031357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3812593734709198031357 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P05LogValue.lo = N3.frac (464851922345) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082P05LogValue.hi = N3.frac (929703844691) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (464851922345 : Int) * (1099511627776 : Int) = (464851922345 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) = N3.frac (464851922345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (929703844691 : Int) * (2199023255552 : Int) = (929703844691 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) = N3.frac (929703844691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P05AtanValue.lo = N3.frac (798822119073) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G022082P05AtanValue.hi = N3.frac (1597644238149) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((464851922345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634659705431 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) - (1 : Rat)) = N3.frac (-634659705431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3812593734709198031357 : Int) * (-634659705431 : Int) * (2765838300460022007942967459840000 : Int) = (-2419699616598615783027278721199867 : Int) * 2515515280229030402500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2419699616598615783027278721199867) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (798822119073 : Int) * (4321622344468784387410886656 : Int) = (1125862624908118022240390625 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.lo) = N3.frac (1125862624908118022240390625) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2419699616598615783027278721199867 : Int) * 4321622344468784387410886656 + (1125862624908118022240390625 : Int) * 2765838300460022007942967459840000) * (2765838300460022007942967459840000 : Int) = (-1699147536657420248793428721199867 : Int) * 2765838300460022007942967459840000 * 4321622344468784387410886656 := rfl
  have hBridge57 : ((q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.lo)) = N3.frac (-1699147536657420248793428721199867) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((929703844691 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269319410861 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1269319410861) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2515515280229030402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (134918941485854732094778900480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3812593734709198031357 : Int) * (-1269319410861 : Int) * (134918941485854732094778900480000 : Int) = (-118034127638863877373654835228497 : Int) * 2515515280229030402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) - (1 : Rat))) = N3.frac (-118034127638863877373654835228497) (134918941485854732094778900480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1597644238149 : Int) * (8643244688937568774821773312 : Int) = (2251725249820464254734453125 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.hi) = N3.frac (2251725249820464254734453125) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (134918941485854732094778900480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-118034127638863877373654835228497 : Int) * 8643244688937568774821773312 + (2251725249820464254734453125 : Int) * 134918941485854732094778900480000) * (5531676600920044015885934919680000 : Int) = (-3398295073308321849289798244368377 : Int) * 134918941485854732094778900480000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.hi)) = N3.frac (-3398295073308321849289798244368377) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2765838300460022007942967459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-675466990804 : Int) * 2765838300460022007942967459840000 ≤ (-1699147536657420248793428721199867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399906789084302933520674306654208 rfl
  have hInt80 : (-1699147536657420248793428721199867 : Int) * 1099511627776 < ((-675466990804 : Int)+1) * 2765838300460022007942967459840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2365931511375719074422293153185791 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.lo))) = N3.frac (-675466990804) 1099511627776 := root129_rdn_cert (-675466990804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-675466990802 : Int)-1) * 5531676600920044015885934919680000 < (-3398295073308321849289798244368377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2435466577247371072445883453800447 rfl
  have hInt84 : (-3398295073308321849289798244368377 : Int) * 1099511627776 ≤ (-675466990802 : Int) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3096210023672672943440051465879552 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.hi))) = N3.frac (-675466990802) 1099511627776 := root129_rup_cert (-675466990802 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P05.g.lo = N3.frac (-168866747701) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-675466990804 : Int) * 274877906944 = (-168866747701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.lo))) = q11EdgeS002G022082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P05.g.hi = N3.frac (-337733495401) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-675466990802 : Int) * 549755813888 = (-337733495401 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P05AtanValue.hi))) = q11EdgeS002G022082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P05.l.lo = N3.frac (464851922345) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (464851922345 : Int) * 1099511627776 = (464851922345 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.lo) = q11EdgeS002G022082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P05.l.hi = N3.frac (929703844691) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (929703844691 : Int) * 2199023255552 = (929703844691 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P05LogValue.hi) = q11EdgeS002G022082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P05.a.lo = N3.frac (798822119073) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (798822119073 : Int) * 549755813888 = (798822119073 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G022082P05AtanValue.lo = q11EdgeS002G022082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P05.a.hi = N3.frac (1597644238149) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1597644238149 : Int) * 1099511627776 = (1597644238149 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082P05AtanValue.hi = q11EdgeS002G022082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P05_exact : edge (q11EdgeS002G022082X - pinnedEdge 5) q11EdgeS002G022082Y = q11EdgeS002G022082P05 := by
  rw [q11EdgeS002G022082P05U_exact]
  exact q11EdgeS002G022082P05AtU_exact

end Li2Lean.P0.Q11Data
end
