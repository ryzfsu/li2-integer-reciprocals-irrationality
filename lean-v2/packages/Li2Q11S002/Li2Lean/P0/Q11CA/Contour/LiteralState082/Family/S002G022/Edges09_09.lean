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
def q11EdgeS002G022082F00U : Rat := ((14542854490048229669589 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082F00LogArgument : Rat := ((212308253529206537571372036310248664111428921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082F00AtanArgument : Rat := ((4847618163349409889863 : Rat) / 300672729150000000000)
theorem q11EdgeS002G022082F00U_exact : q11EdgeS002G022082X + frequencyEdge 0 = q11EdgeS002G022082F00U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 2 + (1 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (14542854490048229669589 : Int) * 5031030560458060805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G022082X + frequencyEdge 0) = N3.frac (14542854490048229669589) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082F00U = N3.frac (14542854490048229669589) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14542854490048229669589 : Int) * 5031030560458060805000 = (14542854490048229669589 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X + frequencyEdge 0) = q11EdgeS002G022082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082F00LogArgument_exact : q11EdgeS002G022082F00U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082F00LogArgument := by
  have hBridge1 : q11EdgeS002G022082F00U = N3.frac (14542854490048229669589) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14542854490048229669589 : Int) * (14542854490048229669589 : Int) * (25311268500262949416796221301077248025000000 : Int) = (211494616718715954233869536310248664111428921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082F00U * q11EdgeS002G022082F00U) = N3.frac (211494616718715954233869536310248664111428921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00U ^ 2) = (q11EdgeS002G022082F00U * q11EdgeS002G022082F00U) := pow_two q11EdgeS002G022082F00U
  have hBridge8 : (q11EdgeS002G022082F00U ^ 2) = N3.frac (211494616718715954233869536310248664111428921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211494616718715954233869536310248664111428921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (212308253529206537571372036310248664111428921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082F00U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (212308253529206537571372036310248664111428921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082F00LogArgument = N3.frac (212308253529206537571372036310248664111428921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212308253529206537571372036310248664111428921 : Int) * 25311268500262949416796221301077248025000000 = (212308253529206537571372036310248664111428921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082F00U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082F00AtanArgument_exact : q11EdgeS002G022082F00U / q11EdgeS002G022082Y = q11EdgeS002G022082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G022082F00U = N3.frac (14542854490048229669589) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14542854490048229669589 : Int) * 1006206112091612161 * (300672729150000000000 : Int) = (4847618163349409889863 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082F00U / q11EdgeS002G022082Y) = N3.frac (4847618163349409889863) (300672729150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082F00AtanArgument = N3.frac (4847618163349409889863) (300672729150000000000) := rfl
  have hInt10 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4847618163349409889863 : Int) * 300672729150000000000 = (4847618163349409889863 : Int) * 300672729150000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082F00U / q11EdgeS002G022082Y) = q11EdgeS002G022082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082F00LogK : Int := 3
def q11EdgeS002G022082F00LogDown : Rat := ((576411730969 : Rat) / 549755813888)
def q11EdgeS002G022082F00LogUp : Rat := ((1152823461939 : Rat) / 1099511627776)
def q11EdgeS002G022082F00LogY : Rat := ((26655917081 : Rat) / 1126167544857)
theorem q11EdgeS002G022082F00LogK_exact : logRed q11EdgeS002G022082F00LogArgument = q11EdgeS002G022082F00LogK := by
  have hBridge1 : q11EdgeS002G022082F00LogArgument = N3.frac (212308253529206537571372036310248664111428921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4474482764872538762438529502426691394409481 : Int) * 212308253529206537571372036310248664111428921 + (-37531490025747035172706522098479629221128396 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082F00LogArgument.num = (212308253529206537571372036310248664111428921 : Int) ∧ q11EdgeS002G022082F00LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (4474482764872538762438529502426691394409481) (-37531490025747035172706522098479629221128396) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212308253529206537571372036310248664111428921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212308253529206537571372036310248664111428921 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212308253529206537571372036310248664111428921 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202490148002103595334369770408617984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212308253529206537571372036310248664111428921 : Int) * 1 * (202490148002103595334369770408617984200000000 : Int) = (212308253529206537571372036310248664111428921 : Int) * 25311268500262949416796221301077248025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082F00LogArgument / pow2z (3 : Int)) = N3.frac (212308253529206537571372036310248664111428921) (202490148002103595334369770408617984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202490148002103595334369770408617984200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202490148002103595334369770408617984199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212308253529206537571372036310248664111428921 : Int) * 3 ≤ (4 : Int) * 202490148002103595334369770408617984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173035831420794768623362972703725944465713237 rfl
  have hBridge42 : (q11EdgeS002G022082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202490148002103595334369770408617984200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202490148002103595334369770408617984199999999 rfl
  have hInt45 : (2 : Int) * 202490148002103595334369770408617984200000000 ≤ (212308253529206537571372036310248664111428921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231944464583412422045376568113510023934286763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G022082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212308253529206537571372036310248664111428921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G022082F00LogDown_exact : rdn (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK) = q11EdgeS002G022082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogArgument = N3.frac (212308253529206537571372036310248664111428921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202490148002103595334369770408617984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212308253529206537571372036310248664111428921 : Int) * 1 * (202490148002103595334369770408617984200000000 : Int) = (212308253529206537571372036310248664111428921 : Int) * 25311268500262949416796221301077248025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK) = N3.frac (212308253529206537571372036310248664111428921) (202490148002103595334369770408617984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202490148002103595334369770408617984200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152823461938 : Int) * 202490148002103595334369770408617984200000000 ≤ (212308253529206537571372036310248664111428921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54516002915386021292072212915700194433309696 rfl
  have hInt18 : (212308253529206537571372036310248664111428921 : Int) * 1099511627776 < ((1152823461938 : Int)+1) * 202490148002103595334369770408617984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147974145086717574042297557492917789766690303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK)) = N3.frac (1152823461938) 1099511627776 := root129_rdn_cert (1152823461938 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F00LogDown = N3.frac (576411730969) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152823461938 : Int) * 549755813888 = (576411730969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK)) = q11EdgeS002G022082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F00LogUp_exact : rup (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK) = q11EdgeS002G022082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogArgument = N3.frac (212308253529206537571372036310248664111428921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202490148002103595334369770408617984200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212308253529206537571372036310248664111428921 : Int) * 1 * (202490148002103595334369770408617984200000000 : Int) = (212308253529206537571372036310248664111428921 : Int) * 25311268500262949416796221301077248025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK) = N3.frac (212308253529206537571372036310248664111428921) (202490148002103595334369770408617984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202490148002103595334369770408617984200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152823461939 : Int)-1) * 202490148002103595334369770408617984200000000 < (212308253529206537571372036310248664111428921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54516002915386021292072212915700194433309695 rfl
  have hInt18 : (212308253529206537571372036310248664111428921 : Int) * 1099511627776 ≤ (1152823461939 : Int) * 202490148002103595334369770408617984200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147974145086717574042297557492917789766690304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK)) = N3.frac (1152823461939) 1099511627776 := root129_rup_cert (1152823461939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F00LogUp = N3.frac (1152823461939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152823461939 : Int) * 1099511627776 = (1152823461939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082F00LogArgument / pow2z q11EdgeS002G022082F00LogK)) = q11EdgeS002G022082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F00LogY_exact : logCoordinate q11EdgeS002G022082F00LogDown = q11EdgeS002G022082F00LogY := by
  have hBridge1 : q11EdgeS002G022082F00LogDown = N3.frac (576411730969) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((576411730969 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (26655917081 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082F00LogDown - (1 : Rat)) = N3.frac (26655917081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((576411730969 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1126167544857 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082F00LogDown + (1 : Rat)) = N3.frac (1126167544857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26655917081 : Int) * 549755813888 * (1126167544857 : Int) = (26655917081 : Int) * 549755813888 * (1126167544857 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082F00LogDown - (1 : Rat)) / (q11EdgeS002G022082F00LogDown + (1 : Rat))) = N3.frac (26655917081) (1126167544857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082F00LogDown = ((q11EdgeS002G022082F00LogDown - (1 : Rat)) / (q11EdgeS002G022082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082F00LogDown = N3.frac (26655917081) (1126167544857) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt23 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26655917081 : Int) * 1126167544857 = (26655917081 : Int) * 1126167544857 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082F00LogDown = q11EdgeS002G022082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082F00LogH0 : Rat := ((421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556 : Rat) / 421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955)
def q11EdgeS002G022082F00LogH1 : Rat := ((110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641 : Rat) / 332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795)
def q11EdgeS002G022082F00LogH2 : Rat := ((52379500156886309938419122442628901191142164090515141702459168903383504416 : Rat) / 261792691437596499961547181970323752616742234807584496981919062458102668955)
def q11EdgeS002G022082F00LogH3 : Rat := ((5900281719477134046254146925376342606415436484125 : Rat) / 41283974324182709562020726131888738716773169807759)
def q11EdgeS002G022082F00LogH4 : Rat := ((516932650785945796544444 : Rat) / 4650262243327224726218313)
def q11EdgeS002G022082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F00LogP1 : Rat := ((710537915429147560561 : Rat) / 1268253339089243107150449)
def q11EdgeS002G022082F00LogP2 : Rat := ((504864129262398451000865969365457162634721 : Rat) / 1608466532111014658260547771372288521432720901601)
def q11EdgeS002G022082F00LogP3 : Rat := ((358725105981056292761096640578392525011997064389950156668838481 : Rat) / 2039943050163089610089978041327198072338251180318840236222745941231968849)
def q11EdgeS002G022082F00LogP4 : Rat := ((254887789015879771899855698826518285240999100313371648715240191140318915046474747841 : Rat) / 2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201)
def q11EdgeS002G022082F00LogP5 : Rat := ((181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801 : Rat) / 3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249)
def q11EdgeS002G022082F00LogP6 : Rat := ((128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361 : Rat) / 4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801)
theorem q11EdgeS002G022082F00LogH6_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 6 0 = q11EdgeS002G022082F00LogH6 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082F00LogH5_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 5 1 = q11EdgeS002G022082F00LogH5 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (710537915429147560561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268253339089243107150449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH6)) = q11EdgeS002G022082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 5 0 q11EdgeS002G022082F00LogH6 q11EdgeS002G022082F00LogH5 q11EdgeS002G022082F00LogH6_exact hBridge32
theorem q11EdgeS002G022082F00LogH4_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 4 2 = q11EdgeS002G022082F00LogH4 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH4 = N3.frac (516932650785945796544444) (4650262243327224726218313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13950786729981674178654939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (710537915429147560561 : Int) * (1 : Int) * (13950786729981674178654939 : Int) = (710537915429147560561 : Int) * 1268253339089243107150449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH5) = N3.frac (710537915429147560561) (13950786729981674178654939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13950786729981674178654939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4650262243327224726218313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13950786729981674178654939 + (710537915429147560561 : Int) * 9) * (4650262243327224726218313 : Int) = (516932650785945796544444 : Int) * 9 * 13950786729981674178654939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH5)) = N3.frac (516932650785945796544444) (4650262243327224726218313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4650262243327224726218313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4650262243327224726218313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (516932650785945796544444 : Int) * 4650262243327224726218313 = (516932650785945796544444 : Int) * 4650262243327224726218313 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH5)) = q11EdgeS002G022082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 4 1 q11EdgeS002G022082F00LogH5 q11EdgeS002G022082F00LogH4 q11EdgeS002G022082F00LogH5_exact hBridge32
theorem q11EdgeS002G022082F00LogH3_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 3 3 = q11EdgeS002G022082F00LogH3 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH3 = N3.frac (5900281719477134046254146925376342606415436484125) (41283974324182709562020726131888738716773169807759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F00LogH4 = N3.frac (516932650785945796544444) (4650262243327224726218313) := rfl
  have hInt19 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4650262243327224726218313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5897710617740387080288675161698391245253309972537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (710537915429147560561 : Int) * (516932650785945796544444 : Int) * (5897710617740387080288675161698391245253309972537 : Int) = (367300248106709423638823382564480166018073084 : Int) * 1268253339089243107150449 * 4650262243327224726218313 := rfl
  have hBridge23 : ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH4) = N3.frac (367300248106709423638823382564480166018073084) (5897710617740387080288675161698391245253309972537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5897710617740387080288675161698391245253309972537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41283974324182709562020726131888738716773169807759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5897710617740387080288675161698391245253309972537 + (367300248106709423638823382564480166018073084 : Int) * 7) * (41283974324182709562020726131888738716773169807759 : Int) = (5900281719477134046254146925376342606415436484125 : Int) * 7 * 5897710617740387080288675161698391245253309972537 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH4)) = N3.frac (5900281719477134046254146925376342606415436484125) (41283974324182709562020726131888738716773169807759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41283974324182709562020726131888738716773169807759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41283974324182709562020726131888738716773169807759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5900281719477134046254146925376342606415436484125 : Int) * 41283974324182709562020726131888738716773169807759 = (5900281719477134046254146925376342606415436484125 : Int) * 41283974324182709562020726131888738716773169807759 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH4)) = q11EdgeS002G022082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 3 2 q11EdgeS002G022082F00LogH4 q11EdgeS002G022082F00LogH3 q11EdgeS002G022082F00LogH4_exact hBridge32
theorem q11EdgeS002G022082F00LogH2_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 2 4 = q11EdgeS002G022082F00LogH2 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH2 = N3.frac (52379500156886309938419122442628901191142164090515141702459168903383504416) (261792691437596499961547181970323752616742234807584496981919062458102668955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F00LogH3 = N3.frac (5900281719477134046254146925376342606415436484125) (41283974324182709562020726131888738716773169807759) := rfl
  have hInt19 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41283974324182709562020726131888738716773169807759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52358538287519299992309436394064750523348446961516899396383812491620533791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (710537915429147560561 : Int) * (5900281719477134046254146925376342606415436484125 : Int) * (52358538287519299992309436394064750523348446961516899396383812491620533791 : Int) = (4192373873401989221937209712830133558743425799648461215071282352594125 : Int) * 1268253339089243107150449 * 41283974324182709562020726131888738716773169807759 := rfl
  have hBridge23 : ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH3) = N3.frac (4192373873401989221937209712830133558743425799648461215071282352594125) (52358538287519299992309436394064750523348446961516899396383812491620533791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52358538287519299992309436394064750523348446961516899396383812491620533791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261792691437596499961547181970323752616742234807584496981919062458102668955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52358538287519299992309436394064750523348446961516899396383812491620533791 + (4192373873401989221937209712830133558743425799648461215071282352594125 : Int) * 5) * (261792691437596499961547181970323752616742234807584496981919062458102668955 : Int) = (52379500156886309938419122442628901191142164090515141702459168903383504416 : Int) * 5 * 52358538287519299992309436394064750523348446961516899396383812491620533791 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH3)) = N3.frac (52379500156886309938419122442628901191142164090515141702459168903383504416) (261792691437596499961547181970323752616742234807584496981919062458102668955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261792691437596499961547181970323752616742234807584496981919062458102668955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261792691437596499961547181970323752616742234807584496981919062458102668955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52379500156886309938419122442628901191142164090515141702459168903383504416 : Int) * 261792691437596499961547181970323752616742234807584496981919062458102668955 = (52379500156886309938419122442628901191142164090515141702459168903383504416 : Int) * 261792691437596499961547181970323752616742234807584496981919062458102668955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH3)) = q11EdgeS002G022082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 2 3 q11EdgeS002G022082F00LogH3 q11EdgeS002G022082F00LogH2 q11EdgeS002G022082F00LogH3_exact hBridge32
theorem q11EdgeS002G022082F00LogH1_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 1 5 = q11EdgeS002G022082F00LogH1 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH1 = N3.frac (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641) (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F00LogH2 = N3.frac (52379500156886309938419122442628901191142164090515141702459168903383504416) (261792691437596499961547181970323752616742234807584496981919062458102668955) := rfl
  have hInt19 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261792691437596499961547181970323752616742234807584496981919062458102668955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (710537915429147560561 : Int) * (52379500156886309938419122442628901191142164090515141702459168903383504416 : Int) * (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) = (37217620852694706271420378352004783100143730363437066961989834504686544502732433059173770937376 : Int) * 1268253339089243107150449 * 261792691437596499961547181970323752616742234807584496981919062458102668955 := rfl
  have hBridge23 : ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH2) = N3.frac (37217620852694706271420378352004783100143730363437066961989834504686544502732433059173770937376) (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 + (37217620852694706271420378352004783100143730363437066961989834504686544502732433059173770937376 : Int) * 3) * (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) = (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641 : Int) * 3 * 332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH2)) = N3.frac (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641) (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641 : Int) * 332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 = (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641 : Int) * 332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH2)) = q11EdgeS002G022082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 1 4 q11EdgeS002G022082F00LogH2 q11EdgeS002G022082F00LogH1 q11EdgeS002G022082F00LogH2_exact hBridge32
theorem q11EdgeS002G022082F00LogH0_exact : hsum (q11EdgeS002G022082F00LogY ^ 2) 0 6 = q11EdgeS002G022082F00LogH0 := by
  have hBridge1 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt2 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge6 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge8 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F00LogH0 = N3.frac (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556) (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F00LogH1 = N3.frac (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641) (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795) := rfl
  have hInt19 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (710537915429147560561 : Int) * (110710369309149916180976567725982839795111547749267355844209627751339059027739822858157750979807641 : Int) * (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) = (78663915025314456783484942481579853748105725124406763568586929560895881966229225979056478531254393888707071704178046601 : Int) * 1268253339089243107150449 * 332019455064891664424115442042892505036034212056711756331742913750503117449711271275295731626610795 := rfl
  have hBridge23 : ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH1) = N3.frac (78663915025314456783484942481579853748105725124406763568586929560895881966229225979056478531254393888707071704178046601) (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 + (78663915025314456783484942481579853748105725124406763568586929560895881966229225979056478531254393888707071704178046601 : Int) * 1) * (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) = (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556 : Int) * 1 * 421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH1)) = N3.frac (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556) (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556 : Int) * 421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 = (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556 : Int) * 421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F00LogY ^ 2) * q11EdgeS002G022082F00LogH1)) = q11EdgeS002G022082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 0 5 q11EdgeS002G022082F00LogH1 q11EdgeS002G022082F00LogH0 q11EdgeS002G022082F00LogH1_exact hBridge32
theorem q11EdgeS002G022082F00LogP0_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F00LogP0 := by
  have hBridge1 : q11EdgeS002G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082F00LogP1_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F00LogP1 := by
  have hBridge1 : q11EdgeS002G022082F00LogP1 = N3.frac (710537915429147560561) (1268253339089243107150449) := rfl
  have hBridge2 : q11EdgeS002G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt4 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge8 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge10 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (710537915429147560561 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1 * 1268253339089243107150449 := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogP0 * (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (710537915429147560561 : Int) * 1268253339089243107150449 = (710537915429147560561 : Int) * 1268253339089243107150449 := rfl
  have hBridge19 : (q11EdgeS002G022082F00LogP0 * (q11EdgeS002G022082F00LogY ^ 2)) = q11EdgeS002G022082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 0 q11EdgeS002G022082F00LogP0 q11EdgeS002G022082F00LogP1 q11EdgeS002G022082F00LogP0_exact hBridge19
theorem q11EdgeS002G022082F00LogP2_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F00LogP2 := by
  have hBridge1 : q11EdgeS002G022082F00LogP2 = N3.frac (504864129262398451000865969365457162634721) (1608466532111014658260547771372288521432720901601) := rfl
  have hBridge2 : q11EdgeS002G022082F00LogP1 = N3.frac (710537915429147560561) (1268253339089243107150449) := rfl
  have hBridge3 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt4 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge8 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge10 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge9.trans hBridge8
  have hInt11 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1608466532111014658260547771372288521432720901601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (710537915429147560561 : Int) * (710537915429147560561 : Int) * (1608466532111014658260547771372288521432720901601 : Int) = (504864129262398451000865969365457162634721 : Int) * 1268253339089243107150449 * 1268253339089243107150449 := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogP1 * (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (504864129262398451000865969365457162634721) (1608466532111014658260547771372288521432720901601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1608466532111014658260547771372288521432720901601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1608466532111014658260547771372288521432720901601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (504864129262398451000865969365457162634721 : Int) * 1608466532111014658260547771372288521432720901601 = (504864129262398451000865969365457162634721 : Int) * 1608466532111014658260547771372288521432720901601 := rfl
  have hBridge19 : (q11EdgeS002G022082F00LogP1 * (q11EdgeS002G022082F00LogY ^ 2)) = q11EdgeS002G022082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 1 q11EdgeS002G022082F00LogP1 q11EdgeS002G022082F00LogP2 q11EdgeS002G022082F00LogP1_exact hBridge19
theorem q11EdgeS002G022082F00LogP3_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F00LogP3 := by
  have hBridge1 : q11EdgeS002G022082F00LogP3 = N3.frac (358725105981056292761096640578392525011997064389950156668838481) (2039943050163089610089978041327198072338251180318840236222745941231968849) := rfl
  have hBridge2 : q11EdgeS002G022082F00LogP2 = N3.frac (504864129262398451000865969365457162634721) (1608466532111014658260547771372288521432720901601) := rfl
  have hBridge3 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt4 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge8 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge10 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge9.trans hBridge8
  have hInt11 : (1608466532111014658260547771372288521432720901601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2039943050163089610089978041327198072338251180318840236222745941231968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (504864129262398451000865969365457162634721 : Int) * (710537915429147560561 : Int) * (2039943050163089610089978041327198072338251180318840236222745941231968849 : Int) = (358725105981056292761096640578392525011997064389950156668838481 : Int) * 1608466532111014658260547771372288521432720901601 * 1268253339089243107150449 := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogP2 * (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (358725105981056292761096640578392525011997064389950156668838481) (2039943050163089610089978041327198072338251180318840236222745941231968849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2039943050163089610089978041327198072338251180318840236222745941231968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2039943050163089610089978041327198072338251180318840236222745941231968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358725105981056292761096640578392525011997064389950156668838481 : Int) * 2039943050163089610089978041327198072338251180318840236222745941231968849 = (358725105981056292761096640578392525011997064389950156668838481 : Int) * 2039943050163089610089978041327198072338251180318840236222745941231968849 := rfl
  have hBridge19 : (q11EdgeS002G022082F00LogP2 * (q11EdgeS002G022082F00LogY ^ 2)) = q11EdgeS002G022082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 2 q11EdgeS002G022082F00LogP2 q11EdgeS002G022082F00LogP3 q11EdgeS002G022082F00LogP2_exact hBridge19
theorem q11EdgeS002G022082F00LogP4_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F00LogP4 := by
  have hBridge1 : q11EdgeS002G022082F00LogP4 = N3.frac (254887789015879771899855698826518285240999100313371648715240191140318915046474747841) (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201) := rfl
  have hBridge2 : q11EdgeS002G022082F00LogP3 = N3.frac (358725105981056292761096640578392525011997064389950156668838481) (2039943050163089610089978041327198072338251180318840236222745941231968849) := rfl
  have hBridge3 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt4 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge8 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge10 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge9.trans hBridge8
  have hInt11 : (2039943050163089610089978041327198072338251180318840236222745941231968849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358725105981056292761096640578392525011997064389950156668838481 : Int) * (710537915429147560561 : Int) * (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 : Int) = (254887789015879771899855698826518285240999100313371648715240191140318915046474747841 : Int) * 2039943050163089610089978041327198072338251180318840236222745941231968849 * 1268253339089243107150449 := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogP3 * (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (254887789015879771899855698826518285240999100313371648715240191140318915046474747841) (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (254887789015879771899855698826518285240999100313371648715240191140318915046474747841 : Int) * 2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 = (254887789015879771899855698826518285240999100313371648715240191140318915046474747841 : Int) * 2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 := rfl
  have hBridge19 : (q11EdgeS002G022082F00LogP3 * (q11EdgeS002G022082F00LogY ^ 2)) = q11EdgeS002G022082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 3 q11EdgeS002G022082F00LogP3 q11EdgeS002G022082F00LogP4 q11EdgeS002G022082F00LogP3_exact hBridge19
theorem q11EdgeS002G022082F00LogP5_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F00LogP5 := by
  have hBridge1 : q11EdgeS002G022082F00LogP5 = N3.frac (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801) (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249) := rfl
  have hBridge2 : q11EdgeS002G022082F00LogP4 = N3.frac (254887789015879771899855698826518285240999100313371648715240191140318915046474747841) (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201) := rfl
  have hBridge3 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt4 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge8 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge10 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge9.trans hBridge8
  have hInt11 : (2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (254887789015879771899855698826518285240999100313371648715240191140318915046474747841 : Int) * (710537915429147560561 : Int) * (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 : Int) = (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801 : Int) * 2587164584921233748759341106827733805475591262779572127260334392861063252854893022924382324363201 * 1268253339089243107150449 := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogP4 * (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801) (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801 : Int) * 3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 = (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801 : Int) * 3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 := rfl
  have hBridge19 : (q11EdgeS002G022082F00LogP4 * (q11EdgeS002G022082F00LogY ^ 2)) = q11EdgeS002G022082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 4 q11EdgeS002G022082F00LogP4 q11EdgeS002G022082F00LogP5 q11EdgeS002G022082F00LogP4_exact hBridge19
theorem q11EdgeS002G022082F00LogP6_exact : (q11EdgeS002G022082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F00LogP6 := by
  have hBridge1 : q11EdgeS002G022082F00LogP6 = N3.frac (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361) (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801) := rfl
  have hBridge2 : q11EdgeS002G022082F00LogP5 = N3.frac (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801) (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249) := rfl
  have hBridge3 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hInt4 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge8 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge10 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge9.trans hBridge8
  have hInt11 : (3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181107438275687587889350712047150438643829005701774471780118367832167632103235522674855727493652751498801 : Int) * (710537915429147560561 : Int) * (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 : Int) = (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361 : Int) * 3281180123599790360131494040823584788510815090770119871641751718663816719575489311891502806233370622066143250023626227249 * 1268253339089243107150449 := rfl
  have hBridge15 : (q11EdgeS002G022082F00LogP5 * (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361) (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361 : Int) * 4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 = (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361 : Int) * 4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 := rfl
  have hBridge19 : (q11EdgeS002G022082F00LogP5 * (q11EdgeS002G022082F00LogY ^ 2)) = q11EdgeS002G022082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00LogY ^ 2) 5 q11EdgeS002G022082F00LogP5 q11EdgeS002G022082F00LogP6 q11EdgeS002G022082F00LogP5_exact hBridge19
def q11EdgeS002G022082F00LogPositive : QI := ⟨((1169214921589 : Rat) / 549755813888), ((584607460795 : Rat) / 274877906944)⟩
theorem q11EdgeS002G022082F00LogPositive_exact : logPos q11EdgeS002G022082F00LogArgument q11EdgeS002G022082F00LogK = q11EdgeS002G022082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082F00LogArgument q11EdgeS002G022082F00LogK q11EdgeS002G022082F00LogDown q11EdgeS002G022082F00LogUp q11EdgeS002G022082F00LogY q11EdgeS002G022082F00LogH0 q11EdgeS002G022082F00LogP6 q11EdgeS002G022082F00LogPositive
    q11EdgeS002G022082F00LogDown_exact q11EdgeS002G022082F00LogUp_exact q11EdgeS002G022082F00LogY_exact q11EdgeS002G022082F00LogH0_exact q11EdgeS002G022082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00LogDown = N3.frac (576411730969) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G022082F00LogUp = N3.frac (1152823461939) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G022082F00LogY = N3.frac (26655917081) (1126167544857) := rfl
  have hBridge7 : q11EdgeS002G022082F00LogH0 = N3.frac (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556) (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955) := rfl
  have hBridge8 : q11EdgeS002G022082F00LogP6 = N3.frac (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361) (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (576411730969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576411730968 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1126167544857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126167544856 rfl
  have hInt15 : (0 : Int) * 1126167544857 ≤ (26655917081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26655917081 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G022082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26655917081 : Int) * (421163446443665077340325220181508294379302709040623123624260057491417374894154024252055249945147150892377090824736210543556 : Int) * (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) = (11226497905950520639319161086731352864488431374785519043899488292471514414341260822105247786368572252530598888008174331947186674880036 : Int) * 1126167544857 * 421084782528639762883541735239026714525554603315498716860691470561856479012187795026076193466615896498488383753032032496955 := rfl
  have hBridge21 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0) = N3.frac (11226497905950520639319161086731352864488431374785519043899488292471514414341260822105247786368572252530598888008174331947186674880036) (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11226497905950520639319161086731352864488431374785519043899488292471514414341260822105247786368572252530598888008174331947186674880036 : Int) * (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) = (22452995811901041278638322173462705728976862749571038087798976584943028828682521644210495572737144505061197776016348663894373349760072 : Int) * 1 * 474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) = N3.frac (22452995811901041278638322173462705728976862749571038087798976584943028828682521644210495572737144505061197776016348663894373349760072) (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4686397187292677702218208410202455149231733536801675000068334186357466522365745640054638064353659572436627907195938387156648019427349388395004874985870518457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26655917081 : Int) * (128683701661120069225741714179408799230544654483242267912202317966093591980123666217254445810302338810491244456850985666387361 : Int) * (4686397187292677702218208410202455149231733536801675000068334186357466522365745640054638064353659572436627907195938387156648019427349388395004874985870518457 : Int) = (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * 1126167544857 * 4161367647908689533287119381035362034624954768833303158289379168703399051950419779219927788615244853472142922785485551454932448160193364906384801 := rfl
  have hBridge31 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) = N3.frac (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241) (4686397187292677702218208410202455149231733536801675000068334186357466522365745640054638064353659572436627907195938387156648019427349388395004874985870518457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1126167544857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (26655917081 : Int) * (26655917081 : Int) * (1268253339089243107150449 : Int) = (710537915429147560561 : Int) * 1126167544857 * 1126167544857 := rfl
  have hBridge36 : (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) = N3.frac (710537915429147560561) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G022082F00LogY ^ 2) = (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogY) := pow_two q11EdgeS002G022082F00LogY
  have hBridge38 : (q11EdgeS002G022082F00LogY ^ 2) = N3.frac (710537915429147560561) (1268253339089243107150449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1268253339089243107150449 - (710537915429147560561 : Int) * 1) * (1268253339089243107150449 : Int) = (1267542801173813959589888 : Int) * 1 * 1268253339089243107150449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2)) = N3.frac (1267542801173813959589888) (1268253339089243107150449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4686397187292677702218208410202455149231733536801675000068334186357466522365745640054638064353659572436627907195938387156648019427349388395004874985870518457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1268253339089243107150449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4683771637029413110595024605904528306040802988711376443701087499520893828780103410490526474366031798637096012327351718830769530186845650165407393583919529984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1267542801173813959589888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * 1268253339089243107150449 * (4683771637029413110595024605904528306040802988711376443701087499520893828780103410490526474366031798637096012327351718830769530186845650165407393583919529984 : Int) = (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * 4686397187292677702218208410202455149231733536801675000068334186357466522365745640054638064353659572436627907195938387156648019427349388395004874985870518457 * (1267542801173813959589888 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))) = N3.frac (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241) (4683771637029413110595024605904528306040802988711376443701087499520893828780103410490526474366031798637096012327351718830769530186845650165407393583919529984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4683771637029413110595024605904528306040802988711376443701087499520893828780103410490526474366031798637096012327351718830769530186845650165407393583919529984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * (2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 : Int) = (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * 1 * 4683771637029413110595024605904528306040802988711376443701087499520893828780103410490526474366031798637096012327351718830769530186845650165407393583919529984 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2)))) = N3.frac (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241) (2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G022082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G022082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G022082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G022082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1152823461939 : Int) * 549755813888 - (576411730969 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G022082F00LogUp - q11EdgeS002G022082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152823461938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (576411730969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1152823461938 : Int) = (1 : Int) * 1099511627776 * (576411730969 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G022082F00LogUp - q11EdgeS002G022082F00LogDown) / q11EdgeS002G022082F00LogDown) = N3.frac (1) (1152823461938) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22452995811901041278638322173462705728976862749571038087798976584943028828682521644210495572737144505061197776016348663894373349760072 : Int) * 2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 - (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * 474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435) * (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) = (42690199809241438654474678570822175316066234391975967565557402659953143321228914421140446201400510689771779161911685947071290539113257925678237587380146930119 : Int) * 474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 * 2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) = N3.frac (42690199809241438654474678570822175316066234391975967565557402659953143321228914421140446201400510689771779161911685947071290539113257925678237587380146930119) (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G022082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((42690199809241438654474678570822175316066234391975967565557402659953143321228914421140446201400510689771779161911685947071290539113257925678237587380146930119 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920) * (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 : Int) = (182873615523532132227600236058860363869445704467761775572861785319237555371586523838365133616257931086841266229829899757489397806819792798014681008130477976443263710063014167 : Int) * 901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogK : Rat) * L2.lo)) = N3.frac (182873615523532132227600236058860363869445704467761775572861785319237555371586523838365133616257931086841266229829899757489397806819792798014681008130477976443263710063014167) (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22452995811901041278638322173462705728976862749571038087798976584943028828682521644210495572737144505061197776016348663894373349760072 : Int) * 2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 + (3430182081154958526866351003889122909891174912373100797502051975800187357307623046812855438998026998872822785118320756296341023642413241 : Int) * 474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435) * (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) = (42690199809241438657115918773311493381753324664970592206173607342480430935305494442506590466527380435817677849940166736203364083654364908026420175584805125689 : Int) * 474212015716922010054344830786828235147478847202109742143538703894006801321154077704736583090514967951950686142886131466772451678410435 * 2341885818514706555297512302952264153020401494355688221850543749760446914390051705245263237183015899318548006163675859415384765093422825082703696791959764992 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) = N3.frac (42690199809241438657115918773311493381753324664970592206173607342480430935305494442506590466527380435817677849940166736203364083654364908026420175584805125689) (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152823461938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((42690199809241438657115918773311493381753324664970592206173607342480430935305494442506590466527380435817677849940166736203364083654364908026420175584805125689 : Int) * 1152823461938 + (1 : Int) * 901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920) * (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) = (42690199810023541095083695295666435166432779852501274850238186841248875736944529474343746187507432801386400433678579394016531309651834677229305216579416489529 : Int) * 901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 * 1152823461938 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogUp - q11EdgeS002G022082F00LogDown) / q11EdgeS002G022082F00LogDown)) = N3.frac (42690199810023541095083695295666435166432779852501274850238186841248875736944529474343746187507432801386400433678579394016531309651834677229305216579416489529) (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G022082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((42690199810023541095083695295666435166432779852501274850238186841248875736944529474343746187507432801386400433678579394016531309651834677229305216579416489529 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920) * (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 : Int) = (182873615523606719328898939714601935860577980256110466786604932969696516125213632706408710445426959543641049966126866006064433256578095712555528503484383932938598599455362793 : Int) * 901626040128162023789542236636621698912854575326939965412459343657772062040169906519426346315461121237640982373015205874923134560967787656840923264904509521920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogUp - q11EdgeS002G022082F00LogDown) / q11EdgeS002G022082F00LogDown)) + ((q11EdgeS002G022082F00LogK : Rat) * L2.hi)) = N3.frac (182873615523606719328898939714601935860577980256110466786604932969696516125213632706408710445426959543641049966126866006064433256578095712555528503484383932938598599455362793) (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2338429843178 : Int) * 85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 ≤ (182873615523532132227600236058860363869445704467761775572861785319237555371586523838365133616257931086841266229829899757489397806819792798014681008130477976443263710063014167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71342677744321803502469703201604170546159000222577477901316991316698941106714230711288541967556399256069640013235533035032104258980990859486079196564488761413618291118702592 rfl
  have hInt114 : (182873615523532132227600236058860363869445704467761775572861785319237555371586523838365133616257931086841266229829899757489397806819792798014681008130477976443263710063014167 : Int) * 1099511627776 < ((2338429843178 : Int)+1) * 85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14643082003008101415203621062600016743351209368996234010119027022245690664389619321463146638272946565086001768858965205908288670188453001220338198541303238586381708881297407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogK : Rat) * L2.lo))) = N3.frac (2338429843178) 1099511627776 := root129_rdn_cert (2338429843178 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2338429843180 : Int)-1) * 85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 < (182873615523606719328898939714601935860577980256110466786604932969696516125213632706408710445426959543641049966126866006064433256578095712555528503484383932938598599455362793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67366303157022958707854127300337972635271922132921181111922784683596476958968328619492009342122565055562492732410502634747614667903796257925397227266601147439771584055738367 rfl
  have hInt118 : (182873615523606719328898939714601935860577980256110466786604932969696516125213632706408710445426959543641049966126866006064433256578095712555528503484383932938598599455362793 : Int) * 1099511627776 ≤ (2338429843180 : Int) * 85985759747329904917673324264204187289510209591573711911436018338944631771103850032751688605829345821155641782094498240940392929169443860706417395105792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18619456590306946209819196963866214654238287458652530799513233655348154812135521413259679263706780765593149049683995606192778261265647602781020167839190852560228415944261632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogUp - q11EdgeS002G022082F00LogDown) / q11EdgeS002G022082F00LogDown)) + ((q11EdgeS002G022082F00LogK : Rat) * L2.hi))) = N3.frac (2338429843180) 1099511627776 := root129_rup_cert (2338429843180 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G022082F00LogPositive.lo = N3.frac (1169214921589) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G022082F00LogPositive.hi = N3.frac (584607460795) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2338429843178 : Int) * 549755813888 = (1169214921589 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogK : Rat) * L2.lo))) = q11EdgeS002G022082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2338429843180 : Int) * 274877906944 = (584607460795 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082F00LogY * q11EdgeS002G022082F00LogP6) / ((1 : Rat) - (q11EdgeS002G022082F00LogY ^ 2))))) + ((q11EdgeS002G022082F00LogUp - q11EdgeS002G022082F00LogDown) / q11EdgeS002G022082F00LogDown)) + ((q11EdgeS002G022082F00LogK : Rat) * L2.hi))) = q11EdgeS002G022082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G022082F00LogValue : QI := ⟨((1169214921589 : Rat) / 549755813888), ((584607460795 : Rat) / 274877906944)⟩
theorem q11EdgeS002G022082F00LogValue_exact : logI q11EdgeS002G022082F00LogArgument = q11EdgeS002G022082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082F00LogArgument q11EdgeS002G022082F00LogK q11EdgeS002G022082F00LogPositive q11EdgeS002G022082F00LogValue q11EdgeS002G022082F00LogK_exact q11EdgeS002G022082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00LogArgument = N3.frac (212308253529206537571372036310248664111428921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (212308253529206537571372036310248664111428921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212308253529206537571372036310248664111428920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F00LogPositive.lo = N3.frac (1169214921589) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082F00LogPositive.hi = N3.frac (584607460795) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G022082F00LogValue.lo = N3.frac (1169214921589) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082F00LogValue.hi = N3.frac (584607460795) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1169214921589 : Int) * 549755813888 = (1169214921589 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082F00LogPositive.lo = q11EdgeS002G022082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (584607460795 : Int) * 274877906944 = (584607460795 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G022082F00LogPositive.hi = q11EdgeS002G022082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082F00AtanMagnitude : Rat := ((4847618163349409889863 : Rat) / 300672729150000000000)
def q11EdgeS002G022082F00AtanReduced : Rat := ((300672729150000000000 : Rat) / 4847618163349409889863)
def q11EdgeS002G022082F00AtanRatio : Rat := ((300672729150000000000 : Rat) / 4847618163349409889863)
def q11EdgeS002G022082F00AtanDown : Rat := ((68197030111 : Rat) / 1099511627776)
def q11EdgeS002G022082F00AtanUp : Rat := ((2131157191 : Rat) / 34359738368)
def q11EdgeS002G022082F00AtanIndex : Nat := 0
theorem q11EdgeS002G022082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082F00AtanArgument = q11EdgeS002G022082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082F00AtanArgument = N3.frac (4847618163349409889863) (300672729150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt5 : (0 : Int) * 300672729150000000000 ≤ (4847618163349409889863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847618163349409889863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082F00AtanMagnitude = N3.frac (4847618163349409889863) (300672729150000000000) := rfl
  have hInt8 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847618163349409889863 : Int) * 300672729150000000000 = (4847618163349409889863 : Int) * 300672729150000000000 := rfl
  have hBridge11 : q11EdgeS002G022082F00AtanArgument = q11EdgeS002G022082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082F00AtanMagnitude = q11EdgeS002G022082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G022082F00AtanMagnitude = N3.frac (4847618163349409889863) (300672729150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt5 : (1 : Int) * 300672729150000000000 < (4847618163349409889863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4546945434199409889862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (300672729150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 300672729150000000000 * (4847618163349409889863 : Int) = (300672729150000000000 : Int) * 1 * (4847618163349409889863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082F00AtanMagnitude) = N3.frac (300672729150000000000) (4847618163349409889863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082F00AtanReduced = N3.frac (300672729150000000000) (4847618163349409889863) := rfl
  have hInt14 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (300672729150000000000 : Int) * 4847618163349409889863 = (300672729150000000000 : Int) * 4847618163349409889863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082F00AtanMagnitude) = q11EdgeS002G022082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082F00AtanIndex_exact : atIdx q11EdgeS002G022082F00AtanReduced = q11EdgeS002G022082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G022082F00AtanReduced = N3.frac (300672729150000000000) (4847618163349409889863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4847618163349409889863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4847618163349409889862 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (300672729150000000000 : Int) * 8 < (1 : Int) * 4847618163349409889863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2442236330149409889862 rfl
  have hBridge13 : q11EdgeS002G022082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082F00AtanIndex]
theorem q11EdgeS002G022082F00AtanRatio_exact : (q11EdgeS002G022082F00AtanReduced - (q11EdgeS002G022082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082F00AtanReduced * ((q11EdgeS002G022082F00AtanIndex : Rat) / 4)) = q11EdgeS002G022082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G022082F00AtanReduced = N3.frac (300672729150000000000) (4847618163349409889863) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((300672729150000000000 : Int) * 1 - (0 : Int) * 4847618163349409889863) * (4847618163349409889863 : Int) = (300672729150000000000 : Int) * 4847618163349409889863 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082F00AtanReduced - ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (300672729150000000000) (4847618163349409889863) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300672729150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4847618163349409889863 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082F00AtanReduced * ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082F00AtanReduced * ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (300672729150000000000 : Int) * 1 * (4847618163349409889863 : Int) = (300672729150000000000 : Int) * 4847618163349409889863 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F00AtanReduced - ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F00AtanReduced * ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (300672729150000000000) (4847618163349409889863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082F00AtanRatio = N3.frac (300672729150000000000) (4847618163349409889863) := rfl
  have hInt35 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4847618163349409889863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (300672729150000000000 : Int) * 4847618163349409889863 = (300672729150000000000 : Int) * 4847618163349409889863 := rfl
  have hBridge38 : ((q11EdgeS002G022082F00AtanReduced - ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F00AtanReduced * ((q11EdgeS002G022082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082F00AtanDown_exact : rdn q11EdgeS002G022082F00AtanRatio = q11EdgeS002G022082F00AtanDown := by
  have hBridge1 : q11EdgeS002G022082F00AtanRatio = N3.frac (300672729150000000000) (4847618163349409889863) := rfl
  have hInt2 : 0 < (4847618163349409889863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68197030111 : Int) * 4847618163349409889863 ≤ (300672729150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2998641997331795335207 rfl
  have hInt4 : (300672729150000000000 : Int) * 1099511627776 < ((68197030111 : Int)+1) * 4847618163349409889863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848976166017614554655 rfl
  have hBridge5 : (rdn q11EdgeS002G022082F00AtanRatio) = N3.frac (68197030111) 1099511627776 := root129_rdn_cert (68197030111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68197030111 : Int) * 1099511627776 = (68197030111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082F00AtanRatio) = q11EdgeS002G022082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082F00AtanUp_exact : rup q11EdgeS002G022082F00AtanRatio = q11EdgeS002G022082F00AtanUp := by
  have hBridge1 : q11EdgeS002G022082F00AtanRatio = N3.frac (300672729150000000000) (4847618163349409889863) := rfl
  have hInt2 : 0 < (4847618163349409889863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68197030112 : Int)-1) * 4847618163349409889863 < (300672729150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2998641997331795335206 rfl
  have hInt4 : (300672729150000000000 : Int) * 1099511627776 ≤ (68197030112 : Int) * 4847618163349409889863 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848976166017614554656 rfl
  have hBridge5 : (rup q11EdgeS002G022082F00AtanRatio) = N3.frac (68197030112) 1099511627776 := root129_rup_cert (68197030112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F00AtanUp = N3.frac (2131157191) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68197030112 : Int) * 34359738368 = (2131157191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082F00AtanRatio) = q11EdgeS002G022082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082F00AtanH0 : Rat := ((1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G022082F00AtanH1 : Rat := ((351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G022082F00AtanH2 : Rat := ((174438633758350083979738227983756816424963344427505579083770871162670510099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G022082F00AtanH3 : Rat := ((144257091192704972530955232395348659092958876462015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082F00AtanH4 : Rat := ((13256326501517275155717047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F00AtanP1 : Rat := ((4650834915960640672321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082F00AtanP2 : Rat := ((21630265415518619585121992276747342895527041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082F00AtanP3 : Rat := ((100598793635989891510333657360202313721531896583645934529875732161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082F00AtanP4 : Rat := ((467868381945780880776480722473322426845423732639421895017510039305765373718725162215681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082F00AtanP5 : Rat := ((2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082F00AtanP6 : Rat := ((10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082F00AtanH6_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 6 0 = q11EdgeS002G022082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082F00AtanH5_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 5 1 = q11EdgeS002G022082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4650834915960640672321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH6)) = q11EdgeS002G022082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F00AtanDown ^ 2) 5 0 q11EdgeS002G022082F00AtanH6 q11EdgeS002G022082F00AtanH5 q11EdgeS002G022082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4575f08d17712870 : q11EdgeS002G022082F00AtanH4 = N3.frac (13256326501517275155717047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanH4_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 4 2 = q11EdgeS002G022082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH4 = N3.frac (13256326501517275155717047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4575f08d17712870
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4650834915960640672321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4650834915960640672321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH5) = N3.frac (-4650834915960640672321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4650834915960640672321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256326501517275155717047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH5)) = N3.frac (13256326501517275155717047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256326501517275155717047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256326501517275155717047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH5)) = q11EdgeS002G022082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F00AtanDown ^ 2) 4 1 q11EdgeS002G022082F00AtanH5 q11EdgeS002G022082F00AtanH4 q11EdgeS002G022082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2181d5700acc8841 : q11EdgeS002G022082F00AtanH3 = N3.frac (144257091192704972530955232395348659092958876462015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanH3_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 3 3 = q11EdgeS002G022082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH3 = N3.frac (144257091192704972530955232395348659092958876462015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2181d5700acc8841
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F00AtanH4 = N3.frac (13256326501517275155717047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4575f08d17712870
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4650834915960640672321 : Int) * (13256326501517275155717047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-61652986150630910172795149080479978996920756087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH4) = N3.frac (-61652986150630910172795149080479978996920756087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-61652986150630910172795149080479978996920756087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144257091192704972530955232395348659092958876462015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH4)) = N3.frac (144257091192704972530955232395348659092958876462015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144257091192704972530955232395348659092958876462015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144257091192704972530955232395348659092958876462015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH4)) = q11EdgeS002G022082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F00AtanDown ^ 2) 3 2 q11EdgeS002G022082F00AtanH4 q11EdgeS002G022082F00AtanH3 q11EdgeS002G022082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2bd8c8bfb075aa08 : q11EdgeS002G022082F00AtanH2 = N3.frac (174438633758350083979738227983756816424963344427505579083770871162670510099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanH2_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 2 4 = q11EdgeS002G022082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH2 = N3.frac (174438633758350083979738227983756816424963344427505579083770871162670510099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bd8c8bfb075aa08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F00AtanH3 = N3.frac (144257091192704972530955232395348659092958876462015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2181d5700acc8841
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4650834915960640672321 : Int) * (144257091192704972530955232395348659092958876462015 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-95845130941992929801644917958423328391512272636139554053628553059769545 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH3) = N3.frac (-95845130941992929801644917958423328391512272636139554053628553059769545) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-95845130941992929801644917958423328391512272636139554053628553059769545 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174438633758350083979738227983756816424963344427505579083770871162670510099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH3)) = N3.frac (174438633758350083979738227983756816424963344427505579083770871162670510099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174438633758350083979738227983756816424963344427505579083770871162670510099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174438633758350083979738227983756816424963344427505579083770871162670510099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH3)) = q11EdgeS002G022082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F00AtanDown ^ 2) 2 3 q11EdgeS002G022082F00AtanH3 q11EdgeS002G022082F00AtanH2 q11EdgeS002G022082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eaecaf26709ab6f9 : q11EdgeS002G022082F00AtanH1 = N3.frac (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanH1_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 1 5 = q11EdgeS002G022082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH1 = N3.frac (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eaecaf26709ab6f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F00AtanH2 = N3.frac (174438633758350083979738227983756816424963344427505579083770871162670510099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bd8c8bfb075aa08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4650834915960640672321 : Int) * (174438633758350083979738227983756816424963344427505579083770871162670510099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-811285288575805089778526814989068797370366324256456996398714925799326737862912976364303380269779 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH2) = N3.frac (-811285288575805089778526814989068797370366324256456996398714925799326737862912976364303380269779) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-811285288575805089778526814989068797370366324256456996398714925799326737862912976364303380269779 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH2)) = N3.frac (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH2)) = q11EdgeS002G022082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F00AtanDown ^ 2) 1 4 q11EdgeS002G022082F00AtanH2 q11EdgeS002G022082F00AtanH1 q11EdgeS002G022082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3da6c51a59725ed3 : q11EdgeS002G022082F00AtanH0 = N3.frac (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanH0_exact : hsum (-q11EdgeS002G022082F00AtanDown ^ 2) 0 6 = q11EdgeS002G022082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge8 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (-4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F00AtanH0 = N3.frac (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3da6c51a59725ed3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F00AtanH1 = N3.frac (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eaecaf26709ab6f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4650834915960640672321 : Int) * (351626575638374358505400054702987030112075879864591250044863150364866928015942777777424440964265261 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1635357155358626670404820693977676627696346503777394103126233420998769256324282229716264869461730456244077168862824540781 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH1) = N3.frac (-1635357155358626670404820693977676627696346503777394103126233420998769256324282229716264869461730456244077168862824540781) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1635357155358626670404820693977676627696346503777394103126233420998769256324282229716264869461730456244077168862824540781 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH1)) = N3.frac (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F00AtanDown ^ 2)) * q11EdgeS002G022082F00AtanH1)) = q11EdgeS002G022082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F00AtanDown ^ 2) 0 5 q11EdgeS002G022082F00AtanH1 q11EdgeS002G022082F00AtanH0 q11EdgeS002G022082F00AtanH1_exact hBridge33
theorem q11EdgeS002G022082F00AtanP0_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a14cd9abc590b25c : q11EdgeS002G022082F00AtanP1 = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanP1_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP1 = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a14cd9abc590b25c
  have hBridge2 : q11EdgeS002G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge10 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4650834915960640672321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00AtanP0 * (q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4650834915960640672321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4650834915960640672321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F00AtanP0 * (q11EdgeS002G022082F00AtanDown ^ 2)) = q11EdgeS002G022082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00AtanDown ^ 2) 0 q11EdgeS002G022082F00AtanP0 q11EdgeS002G022082F00AtanP1 q11EdgeS002G022082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae6f9d0cea12b347 : q11EdgeS002G022082F00AtanP2 = N3.frac (21630265415518619585121992276747342895527041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanP2_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP2 = N3.frac (21630265415518619585121992276747342895527041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae6f9d0cea12b347
  have hBridge2 : q11EdgeS002G022082F00AtanP1 = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a14cd9abc590b25c
  have hBridge3 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge10 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4650834915960640672321 : Int) * (4650834915960640672321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21630265415518619585121992276747342895527041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00AtanP1 * (q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (21630265415518619585121992276747342895527041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21630265415518619585121992276747342895527041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21630265415518619585121992276747342895527041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F00AtanP1 * (q11EdgeS002G022082F00AtanDown ^ 2)) = q11EdgeS002G022082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00AtanDown ^ 2) 1 q11EdgeS002G022082F00AtanP1 q11EdgeS002G022082F00AtanP2 q11EdgeS002G022082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d605f1234cef8d26 : q11EdgeS002G022082F00AtanP3 = N3.frac (100598793635989891510333657360202313721531896583645934529875732161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanP3_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP3 = N3.frac (100598793635989891510333657360202313721531896583645934529875732161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d605f1234cef8d26
  have hBridge2 : q11EdgeS002G022082F00AtanP2 = N3.frac (21630265415518619585121992276747342895527041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae6f9d0cea12b347
  have hBridge3 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge10 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21630265415518619585121992276747342895527041 : Int) * (4650834915960640672321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (100598793635989891510333657360202313721531896583645934529875732161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00AtanP2 * (q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (100598793635989891510333657360202313721531896583645934529875732161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100598793635989891510333657360202313721531896583645934529875732161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (100598793635989891510333657360202313721531896583645934529875732161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F00AtanP2 * (q11EdgeS002G022082F00AtanDown ^ 2)) = q11EdgeS002G022082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00AtanDown ^ 2) 2 q11EdgeS002G022082F00AtanP2 q11EdgeS002G022082F00AtanP3 q11EdgeS002G022082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3128d77f4dfd3983 : q11EdgeS002G022082F00AtanP4 = N3.frac (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanP4_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP4 = N3.frac (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3128d77f4dfd3983
  have hBridge2 : q11EdgeS002G022082F00AtanP3 = N3.frac (100598793635989891510333657360202313721531896583645934529875732161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d605f1234cef8d26
  have hBridge3 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge10 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100598793635989891510333657360202313721531896583645934529875732161 : Int) * (4650834915960640672321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00AtanP3 * (q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F00AtanP3 * (q11EdgeS002G022082F00AtanDown ^ 2)) = q11EdgeS002G022082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00AtanDown ^ 2) 3 q11EdgeS002G022082F00AtanP3 q11EdgeS002G022082F00AtanP4 q11EdgeS002G022082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a06860503526859 : q11EdgeS002G022082F00AtanP5 = N3.frac (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanP5_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP5 = N3.frac (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a06860503526859
  have hBridge2 : q11EdgeS002G022082F00AtanP4 = N3.frac (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3128d77f4dfd3983
  have hBridge3 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge10 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (467868381945780880776480722473322426845423732639421895017510039305765373718725162215681 : Int) * (4650834915960640672321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00AtanP4 * (q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F00AtanP4 * (q11EdgeS002G022082F00AtanDown ^ 2)) = q11EdgeS002G022082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00AtanDown ^ 2) 4 q11EdgeS002G022082F00AtanP4 q11EdgeS002G022082F00AtanP5 q11EdgeS002G022082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e5b060aecfdb570f : q11EdgeS002G022082F00AtanP6 = N3.frac (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanP6_exact : (q11EdgeS002G022082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G022082F00AtanP6 = N3.frac (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e5b060aecfdb570f
  have hBridge2 : q11EdgeS002G022082F00AtanP5 = N3.frac (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a06860503526859
  have hBridge3 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68197030111 : Int) * (68197030111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4650834915960640672321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F00AtanDown ^ 2) = (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanDown) := pow_two q11EdgeS002G022082F00AtanDown
  have hBridge10 : (q11EdgeS002G022082F00AtanDown ^ 2) = N3.frac (4650834915960640672321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2175978606827446754244842218381819084586298273840443648427763828264664685115127958422365919080006581848865601 : Int) * (4650834915960640672321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F00AtanP5 * (q11EdgeS002G022082F00AtanDown ^ 2)) = N3.frac (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F00AtanP5 * (q11EdgeS002G022082F00AtanDown ^ 2)) = q11EdgeS002G022082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F00AtanDown ^ 2) 5 q11EdgeS002G022082F00AtanP5 q11EdgeS002G022082F00AtanP6 q11EdgeS002G022082F00AtanP5_exact hBridge19
def q11EdgeS002G022082F00AtanSeries : QI := ⟨((1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Rat) / (6435 * 2 ^ 520)), ((1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G022082F00AtanShifted : QI := ⟨((1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Rat) / (6435 * 2 ^ 520)), ((1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G022082F00AtanPositive : QI := ⟨((635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651 : Rat) / (122737884521484375 * 2 ^ 520)), ((635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G022082F00AtanValue : QI := ⟨((829499523955 : Rat) / 549755813888), ((207374880989 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5f79cd9b4c976091 : q11EdgeS002G022082F00AtanSeries.lo = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8d803353a020a35 : q11EdgeS002G022082F00AtanSeries.hi = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanSeries_exact : atser q11EdgeS002G022082F00AtanRatio = q11EdgeS002G022082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082F00AtanRatio q11EdgeS002G022082F00AtanDown q11EdgeS002G022082F00AtanUp q11EdgeS002G022082F00AtanH0 q11EdgeS002G022082F00AtanP6 q11EdgeS002G022082F00AtanSeries
    q11EdgeS002G022082F00AtanDown_exact q11EdgeS002G022082F00AtanUp_exact q11EdgeS002G022082F00AtanH0_exact q11EdgeS002G022082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00AtanDown = N3.frac (68197030111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F00AtanUp = N3.frac (2131157191) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G022082F00AtanH0 = N3.frac (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3da6c51a59725ed3
  have hBridge7 : q11EdgeS002G022082F00AtanP6 = N3.frac (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e5b060aecfdb570f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68197030111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68197030111 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (68197030111 : Int) * (1276578332497661125209275169447513201165508020946688244748050148066621803642012109111958185004206496104527992957647184680339 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (87058850980393165592971079907296685013954150799113316952812513556237415577023429269734829812904779076502299739175061001359456692687629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanH0) = N3.frac (87058850980393165592971079907296685013954150799113316952812513556237415577023429269734829812904779076502299739175061001359456692687629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68197030111 : Int) * (10120117281016480296764168018749813489120170132681336801124554420973927576887690169560030016630165020281003994849658281155809729921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) = N3.frac (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) / (13 : Rat)) = N3.frac (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((87058850980393165592971079907296685013954150799113316952812513556237415577023429269734829812904779076502299739175061001359456692687629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanH0) - ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) / (13 : Rat))) = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((87058850980393165592971079907296685013954150799113316952812513556237415577023429269734829812904779076502299739175061001359456692687629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (690161942940332355485664182240544243093162213435911990994023656508617108906943074158724062666191194639002555118073434718043260034009214651231 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1368220006090336056640780305204257191504196479751718262545385606969619477098606613464976712125831862005347429614207582746959245957780914114872684076710978616497 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanH0) + ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) / (13 : Rat))) = N3.frac (1368220006090336056640780305204257191504196479751718262545385606969619477098606613464976712125831862005347429614207582746959245957780914114872684076710978616497) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2131157191 : Int) * 1099511627776 - (68197030111 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082F00AtanUp - q11EdgeS002G022082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1368220006090336056640780305204257191504196479751718262545385606969619477098606613464976712125831862005347429614207582746959245957780914114872684076710978616497 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanH0) + ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F00AtanUp - q11EdgeS002G022082F00AtanDown)) = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082F00AtanSeries.lo = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f79cd9b4c976091
  have hBridge52 : q11EdgeS002G022082F00AtanSeries.hi = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8d803353a020a35
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanH0) - ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) / (13 : Rat))) = q11EdgeS002G022082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanH0) + ((q11EdgeS002G022082F00AtanDown * q11EdgeS002G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F00AtanUp - q11EdgeS002G022082F00AtanDown)) = q11EdgeS002G022082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b2e563b6c67e4475 : q11EdgeS002G022082F00AtanShifted.lo = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49e5d88a3ff0a90d : q11EdgeS002G022082F00AtanShifted.hi = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanShifted_exact : atanS q11EdgeS002G022082F00AtanReduced = q11EdgeS002G022082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082F00AtanReduced q11EdgeS002G022082F00AtanRatio q11EdgeS002G022082F00AtanIndex q11EdgeS002G022082F00AtanSeries q11EdgeS002G022082F00AtanShifted
    q11EdgeS002G022082F00AtanIndex_exact q11EdgeS002G022082F00AtanRatio_exact q11EdgeS002G022082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00AtanSeries.lo = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f79cd9b4c976091
  have hBridge5 : q11EdgeS002G022082F00AtanSeries.hi = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8d803353a020a35
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082F00AtanSeries.lo) = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082F00AtanSeries.hi) = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082F00AtanShifted.lo = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e563b6c67e4475
  have hBridge17 : q11EdgeS002G022082F00AtanShifted.hi = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49e5d88a3ff0a90d
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082F00AtanSeries.lo) = q11EdgeS002G022082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082F00AtanSeries.hi) = q11EdgeS002G022082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9ad1fcae6a73d298 : q11EdgeS002G022082F00AtanPositive.lo = N3.frac (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8de97c805a136690 : q11EdgeS002G022082F00AtanPositive.hi = N3.frac (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F00AtanPositive_exact : atanP q11EdgeS002G022082F00AtanMagnitude = q11EdgeS002G022082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082F00AtanMagnitude q11EdgeS002G022082F00AtanReduced q11EdgeS002G022082F00AtanShifted q11EdgeS002G022082F00AtanPositive
    q11EdgeS002G022082F00AtanReduced_exact q11EdgeS002G022082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00AtanMagnitude = N3.frac (4847618163349409889863) (300672729150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt7 : (1 : Int) * 300672729150000000000 < (4847618163349409889863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4546945434199409889862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082F00AtanShifted.lo = N3.frac (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e563b6c67e4475
  have hBridge24 : q11EdgeS002G022082F00AtanShifted.hi = N3.frac (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49e5d88a3ff0a90d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1368220006110424508562063715213197769677915504929210491593434696325398152133795880604281903891306031778561000448621069048725497576113121838368904192656955899057 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F00AtanShifted.hi) = N3.frac (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1368220006090335373380456794275225260696656061612917600314794305416748393015186669934038894252188444868525390084924890134429679065080543252045250407588473897807 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F00AtanShifted.lo) = N3.frac (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082F00AtanPositive.lo = N3.frac (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ad1fcae6a73d298
  have hBridge46 : q11EdgeS002G022082F00AtanPositive.hi = N3.frac (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de97c805a136690
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F00AtanShifted.hi) = q11EdgeS002G022082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F00AtanShifted.lo) = q11EdgeS002G022082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082F00AtanValue_exact : atanI q11EdgeS002G022082F00AtanArgument = q11EdgeS002G022082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082F00AtanArgument q11EdgeS002G022082F00AtanMagnitude q11EdgeS002G022082F00AtanPositive q11EdgeS002G022082F00AtanValue
    q11EdgeS002G022082F00AtanMagnitude_exact q11EdgeS002G022082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00AtanArgument = N3.frac (4847618163349409889863) (300672729150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (300672729150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300672729149999999999 rfl
  have hInt7 : (0 : Int) * 300672729150000000000 ≤ (4847618163349409889863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847618163349409889863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F00AtanPositive.lo = N3.frac (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ad1fcae6a73d298
  have hBridge10 : q11EdgeS002G022082F00AtanPositive.hi = N3.frac (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de97c805a136690
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1658999047910 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 251827323553554492532706622035643217966779501613235359017420629464748442587623567471639264057010239237766704749673095959913362134317956957259246971356242788587535535676850176 rfl
  have hInt13 : (635656788089885626461843516521000170397041759187181649296578950978559425860070381264352097034221182066440607866109849602568290207089692698526137539220217964740724378124093651 : Int) * 1099511627776 < ((1658999047910 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169458047682678966137990891946068792923502329712507079389078969609223977009658047741837596825333625787552411497543885178972898783137493128704134529396448411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G022082F00AtanPositive.lo) = N3.frac (1658999047910) 1099511627776 := root129_rdn_cert (1658999047910 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1658999047912 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251841654877135029881955837475458471529743826541445527861314309462140425526130620294791615050458522873192291787968443435653600500948354063303702609359535203696921888300204031 rfl
  have hInt17 : (635656788090268796309180177922659634141606402521027070222891634681022674778455746589705537044330652026625797849150417555058010988807813786363277694383294813888230799788013357 : Int) * 1099511627776 ≤ (1658999047912 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169443716359098428788741676506253539360538004784296910545185289611831994071150994918685245831885342152126824459248537703232660416507096022659678891393155996303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G022082F00AtanPositive.hi) = N3.frac (1658999047912) 1099511627776 := root129_rup_cert (1658999047912 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082F00AtanValue.lo = N3.frac (829499523955) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G022082F00AtanValue.hi = N3.frac (207374880989) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658999047910 : Int) * 549755813888 = (829499523955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082F00AtanPositive.lo) = q11EdgeS002G022082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658999047912 : Int) * 137438953472 = (207374880989 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082F00AtanPositive.hi) = q11EdgeS002G022082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082F00 : EV := ⟨⟨((249465009545 : Rat) / 549755813888), ((498930019095 : Rat) / 1099511627776)⟩, ⟨((1169214921589 : Rat) / 1099511627776), ((584607460795 : Rat) / 549755813888)⟩, ⟨((829499523955 : Rat) / 549755813888), ((207374880989 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G022082F00AtU_exact : edge q11EdgeS002G022082F00U q11EdgeS002G022082Y = q11EdgeS002G022082F00 := by
  refine q11Edge082_exact q11EdgeS002G022082F00U q11EdgeS002G022082Y q11EdgeS002G022082F00LogArgument q11EdgeS002G022082F00AtanArgument q11EdgeS002G022082F00LogValue q11EdgeS002G022082F00AtanValue q11EdgeS002G022082F00
    q11EdgeS002G022082F00LogArgument_exact q11EdgeS002G022082F00AtanArgument_exact q11EdgeS002G022082F00LogValue_exact q11EdgeS002G022082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F00U = N3.frac (14542854490048229669589) (5031030560458060805000) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (14542854490048229669589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14542854490048229669589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082F00LogValue.lo = N3.frac (1169214921589) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082F00LogValue.hi = N3.frac (584607460795) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1169214921589 : Int) * (1099511627776 : Int) = (1169214921589 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) = N3.frac (1169214921589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (584607460795 : Int) * (549755813888 : Int) = (584607460795 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) = N3.frac (584607460795) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082F00AtanValue.lo = N3.frac (829499523955) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G022082F00AtanValue.hi = N3.frac (207374880989) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1169214921589 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (69703293813 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) - (1 : Rat)) = N3.frac (69703293813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14542854490048229669589 : Int) * (69703293813 : Int) * (5531676600920044015885934919680000 : Int) = (1013684859399538037199865977952857 : Int) * 5031030560458060805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) - (1 : Rat))) = N3.frac (1013684859399538037199865977952857) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (829499523955 : Int) * (4321622344468784387410886656 : Int) = (1169099464200823367757421875 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.lo) = N3.frac (1169099464200823367757421875) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1013684859399538037199865977952857 : Int) * 4321622344468784387410886656 + (1169099464200823367757421875 : Int) * 5531676600920044015885934919680000) * (5531676600920044015885934919680000 : Int) = (2510132173576591947929365977952857 : Int) * 5531676600920044015885934919680000 * 4321622344468784387410886656 := rfl
  have hBridge57 : ((q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.lo)) = N3.frac (2510132173576591947929365977952857) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((584607460795 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34851646907 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) - (1 : Rat)) = N3.frac (34851646907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14542854490048229669589 : Int) * (34851646907 : Int) * (2765838300460022007942967459840000 : Int) = (506842429707040445844957103811223 : Int) * 5031030560458060805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) - (1 : Rat))) = N3.frac (506842429707040445844957103811223) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080405586117196096852721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (207374880989 : Int) * (1080405586117196096852721664 : Int) = (292274866050558192793828125 : Int) * 1006206112091612161 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.hi) = N3.frac (292274866050558192793828125) (1080405586117196096852721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080405586117196096852721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2765838300460022007942967459840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((506842429707040445844957103811223 : Int) * 1080405586117196096852721664 + (292274866050558192793828125 : Int) * 2765838300460022007942967459840000) * (2765838300460022007942967459840000 : Int) = (1255066086796469419397157103811223 : Int) * 2765838300460022007942967459840000 * 1080405586117196096852721664 := rfl
  have hBridge77 : ((q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.hi)) = N3.frac (1255066086796469419397157103811223) (2765838300460022007942967459840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (498930019090 : Int) * 5531676600920044015885934919680000 ≤ (2510132173576591947929365977952857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5363716068742046352139911568556032 rfl
  have hInt80 : (2510132173576591947929365977952857 : Int) * 1099511627776 < ((498930019090 : Int)+1) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167960532177997663746023351123967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.lo))) = N3.frac (498930019090) 1099511627776 := root129_rdn_cert (498930019090 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2765838300460022007942967459840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((498930019095 : Int)-1) * 2765838300460022007942967459840000 < (1255066086796469419397157103811223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 605303124528861437287735962370047 rfl
  have hInt84 : (1255066086796469419397157103811223 : Int) * 1099511627776 ≤ (498930019095 : Int) * 2765838300460022007942967459840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2160535175931160570655231497469952 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.hi))) = N3.frac (498930019095) 1099511627776 := root129_rup_cert (498930019095 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082F00.g.lo = N3.frac (249465009545) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (498930019090 : Int) * 549755813888 = (249465009545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.lo))) = q11EdgeS002G022082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082F00.g.hi = N3.frac (498930019095) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (498930019095 : Int) * 1099511627776 = (498930019095 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F00AtanValue.hi))) = q11EdgeS002G022082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082F00.l.lo = N3.frac (1169214921589) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1169214921589 : Int) * 1099511627776 = (1169214921589 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.lo) = q11EdgeS002G022082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082F00.l.hi = N3.frac (584607460795) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (584607460795 : Int) * 549755813888 = (584607460795 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F00LogValue.hi) = q11EdgeS002G022082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082F00.a.lo = N3.frac (829499523955) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (829499523955 : Int) * 549755813888 = (829499523955 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G022082F00AtanValue.lo = q11EdgeS002G022082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082F00.a.hi = N3.frac (207374880989) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207374880989 : Int) * 137438953472 = (207374880989 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G022082F00AtanValue.hi = q11EdgeS002G022082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082F00_exact : edge (q11EdgeS002G022082X + frequencyEdge 0) q11EdgeS002G022082Y = q11EdgeS002G022082F00 := by
  rw [q11EdgeS002G022082F00U_exact]
  exact q11EdgeS002G022082F00AtU_exact

end Li2Lean.P0.Q11Data
end
