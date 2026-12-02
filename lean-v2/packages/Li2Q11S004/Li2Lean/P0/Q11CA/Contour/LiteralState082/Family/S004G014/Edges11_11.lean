/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082F02U : Rat := ((25950416508979679409541 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082F02LogArgument : Rat := ((689251672557531595874183189951134602401830681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082F02AtanArgument : Rat := ((25950416508979679409541 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082F02U_exact : q11EdgeS004G014082X + frequencyEdge 2 = q11EdgeS004G014082F02U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 2 + (5 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (25950416508979679409541 : Int) * 5603632866192731045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G014082X + frequencyEdge 2) = N3.frac (25950416508979679409541) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082F02U = N3.frac (25950416508979679409541) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25950416508979679409541 : Int) * 5603632866192731045000 = (25950416508979679409541 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X + frequencyEdge 2) = q11EdgeS004G014082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082F02LogArgument_exact : q11EdgeS004G014082F02U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082F02LogArgument := by
  have hBridge1 : q11EdgeS004G014082F02U = N3.frac (25950416508979679409541) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25950416508979679409541 : Int) * (25950416508979679409541 : Int) * (31400701299075361992158195195706792025000000 : Int) = (673424116989525091508760689951134602401830681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082F02U * q11EdgeS004G014082F02U) = N3.frac (673424116989525091508760689951134602401830681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02U ^ 2) = (q11EdgeS004G014082F02U * q11EdgeS004G014082F02U) := pow_two q11EdgeS004G014082F02U
  have hBridge8 : (q11EdgeS004G014082F02U ^ 2) = N3.frac (673424116989525091508760689951134602401830681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((673424116989525091508760689951134602401830681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (689251672557531595874183189951134602401830681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082F02U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (689251672557531595874183189951134602401830681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082F02LogArgument = N3.frac (689251672557531595874183189951134602401830681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (689251672557531595874183189951134602401830681 : Int) * 31400701299075361992158195195706792025000000 = (689251672557531595874183189951134602401830681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082F02U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082F02AtanArgument_exact : q11EdgeS004G014082F02U / q11EdgeS004G014082Y = q11EdgeS004G014082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G014082F02U = N3.frac (25950416508979679409541) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25950416508979679409541 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (25950416508979679409541 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082F02U / q11EdgeS004G014082Y) = N3.frac (25950416508979679409541) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082F02AtanArgument = N3.frac (25950416508979679409541) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25950416508979679409541 : Int) * 3978386050650000000000 = (25950416508979679409541 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082F02U / q11EdgeS004G014082Y) = q11EdgeS004G014082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082F02LogK : Int := 5
def q11EdgeS004G014082F02LogDown : Rat := ((188550781981 : Rat) / 274877906944)
def q11EdgeS004G014082F02LogUp : Rat := ((754203127925 : Rat) / 1099511627776)
def q11EdgeS004G014082F02LogY : Rat := ((-86327124963 : Rat) / 463428688925)
theorem q11EdgeS004G014082F02LogK_exact : logRed q11EdgeS004G014082F02LogArgument = q11EdgeS004G014082F02LogK := by
  have hBridge1 : q11EdgeS004G014082F02LogArgument = N3.frac (689251672557531595874183189951134602401830681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12567802711170218360592838347800819577040279 : Int) * 689251672557531595874183189951134602401830681 + (275865782631492665787003760369582915902961331 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082F02LogArgument.num = (689251672557531595874183189951134602401830681 : Int) ∧ q11EdgeS004G014082F02LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (-12567802711170218360592838347800819577040279) (275865782631492665787003760369582915902961331) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 689251672557531595874183189951134602401830681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (689251672557531595874183189951134602401830681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 689251672557531595874183189951134602401830681 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (502411220785205791874531123131308672400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (689251672557531595874183189951134602401830681 : Int) * 1 * (502411220785205791874531123131308672400000000 : Int) = (689251672557531595874183189951134602401830681 : Int) * 31400701299075361992158195195706792025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082F02LogArgument / pow2z (4 : Int)) = N3.frac (689251672557531595874183189951134602401830681) (502411220785205791874531123131308672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (502411220785205791874531123131308672400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502411220785205791874531123131308672399999999 rfl
  have hInt41 : (4 : Int) * 502411220785205791874531123131308672400000000 < (689251672557531595874183189951134602401830681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58110134531771620124425077328169117605492042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G014082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G014082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 689251672557531595874183189951134602401830681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G014082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G014082F02LogDown_exact : rdn (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK) = q11EdgeS004G014082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogArgument = N3.frac (689251672557531595874183189951134602401830681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004822441570411583749062246262617344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (689251672557531595874183189951134602401830681 : Int) * 1 * (1004822441570411583749062246262617344800000000 : Int) = (689251672557531595874183189951134602401830681 : Int) * 31400701299075361992158195195706792025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK) = N3.frac (689251672557531595874183189951134602401830681) (1004822441570411583749062246262617344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1004822441570411583749062246262617344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754203127924 : Int) * 1004822441570411583749062246262617344800000000 ≤ (689251672557531595874183189951134602401830681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426970836548732044544632385659795113448595456 rfl
  have hInt18 : (689251672557531595874183189951134602401830681 : Int) * 1099511627776 < ((754203127924 : Int)+1) * 1004822441570411583749062246262617344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577851605021679539204429860602822231351404543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK)) = N3.frac (754203127924) 1099511627776 := root129_rdn_cert (754203127924 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F02LogDown = N3.frac (188550781981) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754203127924 : Int) * 274877906944 = (188550781981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK)) = q11EdgeS004G014082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F02LogUp_exact : rup (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK) = q11EdgeS004G014082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G014082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogArgument = N3.frac (689251672557531595874183189951134602401830681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004822441570411583749062246262617344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (689251672557531595874183189951134602401830681 : Int) * 1 * (1004822441570411583749062246262617344800000000 : Int) = (689251672557531595874183189951134602401830681 : Int) * 31400701299075361992158195195706792025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK) = N3.frac (689251672557531595874183189951134602401830681) (1004822441570411583749062246262617344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1004822441570411583749062246262617344800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754203127925 : Int)-1) * 1004822441570411583749062246262617344800000000 < (689251672557531595874183189951134602401830681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426970836548732044544632385659795113448595455 rfl
  have hInt18 : (689251672557531595874183189951134602401830681 : Int) * 1099511627776 ≤ (754203127925 : Int) * 1004822441570411583749062246262617344800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577851605021679539204429860602822231351404544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK)) = N3.frac (754203127925) 1099511627776 := root129_rup_cert (754203127925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F02LogUp = N3.frac (754203127925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754203127925 : Int) * 1099511627776 = (754203127925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082F02LogArgument / pow2z q11EdgeS004G014082F02LogK)) = q11EdgeS004G014082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F02LogY_exact : logCoordinate q11EdgeS004G014082F02LogDown = q11EdgeS004G014082F02LogY := by
  have hBridge1 : q11EdgeS004G014082F02LogDown = N3.frac (188550781981) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188550781981 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86327124963 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082F02LogDown - (1 : Rat)) = N3.frac (-86327124963) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188550781981 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463428688925 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082F02LogDown + (1 : Rat)) = N3.frac (463428688925) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86327124963 : Int) * 274877906944 * (463428688925 : Int) = (-86327124963 : Int) * 274877906944 * (463428688925 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082F02LogDown - (1 : Rat)) / (q11EdgeS004G014082F02LogDown + (1 : Rat))) = N3.frac (-86327124963) (463428688925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082F02LogDown = ((q11EdgeS004G014082F02LogDown - (1 : Rat)) / (q11EdgeS004G014082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082F02LogDown = N3.frac (-86327124963) (463428688925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt23 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86327124963 : Int) * 463428688925 = (-86327124963 : Int) * 463428688925 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082F02LogDown = q11EdgeS004G014082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082F02LogH0 : Rat := ((35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068 : Rat) / 35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125)
def q11EdgeS004G014082F02LogH1 : Rat := ((167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341 : Rat) / 491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375)
def q11EdgeS004G014082F02LogH2 : Rat := ((156438159848415519961926726914118642179734504758631789533422902279595488 : Rat) / 762760542536216402854719418037967977435092640490460229706409466064453125)
def q11EdgeS004G014082F02LogH3 : Rat := ((521451569804062804542218946348346767846900849127 : Rat) / 3551586428006089003830215592627759979024248828125)
def q11EdgeS004G014082F02LogH4 : Rat := ((2429498999445585353974196 : Rat) / 21261848822155697347906875)
def q11EdgeS004G014082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F02LogP1 : Rat := ((7452372504377417751369 : Rat) / 214766149718744417655625)
def q11EdgeS004G014082F02LogP2 : Rat := ((55537855944000545361790132075000432301374161 : Rat) / 46124499065014142906885916787373506221094140625)
def q11EdgeS004G014082F02LogP3 : Rat := ((413888790589143600721449649110818201691114424071356693573338976409 : Rat) / 9905981071898914322788563870622960745910294032343639346836486572265625)
def q11EdgeS004G014082F02LogP4 : Rat := ((3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921 : Rat) / 2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625)
def q11EdgeS004G014082F02LogP5 : Rat := ((22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849 : Rat) / 456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625)
def q11EdgeS004G014082F02LogP6 : Rat := ((171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281 : Rat) / 98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625)
theorem q11EdgeS004G014082F02LogH6_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 6 0 = q11EdgeS004G014082F02LogH6 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082F02LogH5_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 5 1 = q11EdgeS004G014082F02LogH5 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7452372504377417751369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214766149718744417655625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH6)) = q11EdgeS004G014082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 5 0 q11EdgeS004G014082F02LogH6 q11EdgeS004G014082F02LogH5 q11EdgeS004G014082F02LogH6_exact hBridge32
theorem q11EdgeS004G014082F02LogH4_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 4 2 = q11EdgeS004G014082F02LogH4 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH4 = N3.frac (2429498999445585353974196) (21261848822155697347906875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2362427646906188594211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7452372504377417751369 : Int) * (1 : Int) * (2362427646906188594211875 : Int) = (7452372504377417751369 : Int) * 214766149718744417655625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH5) = N3.frac (7452372504377417751369) (2362427646906188594211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2362427646906188594211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21261848822155697347906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2362427646906188594211875 + (7452372504377417751369 : Int) * 9) * (21261848822155697347906875 : Int) = (2429498999445585353974196 : Int) * 9 * 2362427646906188594211875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH5)) = N3.frac (2429498999445585353974196) (21261848822155697347906875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21261848822155697347906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21261848822155697347906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2429498999445585353974196 : Int) * 21261848822155697347906875 = (2429498999445585353974196 : Int) * 21261848822155697347906875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH5)) = q11EdgeS004G014082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 4 1 q11EdgeS004G014082F02LogH5 q11EdgeS004G014082F02LogH4 q11EdgeS004G014082F02LogH5_exact hBridge32
theorem q11EdgeS004G014082F02LogH3_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 3 3 = q11EdgeS004G014082F02LogH3 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH3 = N3.frac (521451569804062804542218946348346767846900849127) (3551586428006089003830215592627759979024248828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F02LogH4 = N3.frac (2429498999445585353974196) (21261848822155697347906875) := rfl
  have hInt19 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21261848822155697347906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (507369489715155571975745084661108568432035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7452372504377417751369 : Int) * (2429498999445585353974196 : Int) * (507369489715155571975745084661108568432035546875 : Int) = (2011725726986747509496265955319742773552186036 : Int) * 214766149718744417655625 * 21261848822155697347906875 := rfl
  have hBridge23 : ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH4) = N3.frac (2011725726986747509496265955319742773552186036) (507369489715155571975745084661108568432035546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (507369489715155571975745084661108568432035546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3551586428006089003830215592627759979024248828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 507369489715155571975745084661108568432035546875 + (2011725726986747509496265955319742773552186036 : Int) * 7) * (3551586428006089003830215592627759979024248828125 : Int) = (521451569804062804542218946348346767846900849127 : Int) * 7 * 507369489715155571975745084661108568432035546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH4)) = N3.frac (521451569804062804542218946348346767846900849127) (3551586428006089003830215592627759979024248828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3551586428006089003830215592627759979024248828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3551586428006089003830215592627759979024248828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (521451569804062804542218946348346767846900849127 : Int) * 3551586428006089003830215592627759979024248828125 = (521451569804062804542218946348346767846900849127 : Int) * 3551586428006089003830215592627759979024248828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH4)) = q11EdgeS004G014082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 3 2 q11EdgeS004G014082F02LogH4 q11EdgeS004G014082F02LogH3 q11EdgeS004G014082F02LogH4_exact hBridge32
theorem q11EdgeS004G014082F02LogH2_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 2 4 = q11EdgeS004G014082F02LogH2 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH2 = N3.frac (156438159848415519961926726914118642179734504758631789533422902279595488) (762760542536216402854719418037967977435092640490460229706409466064453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F02LogH3 = N3.frac (521451569804062804542218946348346767846900849127) (3551586428006089003830215592627759979024248828125) := rfl
  have hInt19 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3551586428006089003830215592627759979024248828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7452372504377417751369 : Int) * (521451569804062804542218946348346767846900849127 : Int) * (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) = (3886051341172239390982843306525046692715976660539743592141009066704863 : Int) * 214766149718744417655625 * 3551586428006089003830215592627759979024248828125 := rfl
  have hBridge23 : ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH3) = N3.frac (3886051341172239390982843306525046692715976660539743592141009066704863) (762760542536216402854719418037967977435092640490460229706409466064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 762760542536216402854719418037967977435092640490460229706409466064453125 + (3886051341172239390982843306525046692715976660539743592141009066704863 : Int) * 5) * (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) = (156438159848415519961926726914118642179734504758631789533422902279595488 : Int) * 5 * 762760542536216402854719418037967977435092640490460229706409466064453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH3)) = N3.frac (156438159848415519961926726914118642179734504758631789533422902279595488) (762760542536216402854719418037967977435092640490460229706409466064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156438159848415519961926726914118642179734504758631789533422902279595488 : Int) * 762760542536216402854719418037967977435092640490460229706409466064453125 = (156438159848415519961926726914118642179734504758631789533422902279595488 : Int) * 762760542536216402854719418037967977435092640490460229706409466064453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH3)) = q11EdgeS004G014082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 2 3 q11EdgeS004G014082F02LogH3 q11EdgeS004G014082F02LogH2 q11EdgeS004G014082F02LogH3_exact hBridge32
theorem q11EdgeS004G014082F02LogH1_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 1 5 = q11EdgeS004G014082F02LogH1 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH1 = N3.frac (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341) (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F02LogH2 = N3.frac (156438159848415519961926726914118642179734504758631789533422902279595488) (762760542536216402854719418037967977435092640490460229706409466064453125) := rfl
  have hInt19 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (762760542536216402854719418037967977435092640490460229706409466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163815144877883771827622136443494841236957740113775185207890005927386124398306976940460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7452372504377417751369 : Int) * (156438159848415519961926726914118642179734504758631789533422902279595488 : Int) * (163815144877883771827622136443494841236957740113775185207890005927386124398306976940460205078125 : Int) = (1165835441089731167449419033959085856138736839593243618506619466051081276461752705211878223072 : Int) * 214766149718744417655625 * 762760542536216402854719418037967977435092640490460229706409466064453125 := rfl
  have hBridge23 : ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH2) = N3.frac (1165835441089731167449419033959085856138736839593243618506619466051081276461752705211878223072) (163815144877883771827622136443494841236957740113775185207890005927386124398306976940460205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163815144877883771827622136443494841236957740113775185207890005927386124398306976940460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163815144877883771827622136443494841236957740113775185207890005927386124398306976940460205078125 + (1165835441089731167449419033959085856138736839593243618506619466051081276461752705211878223072 : Int) * 3) * (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 : Int) = (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341 : Int) * 3 * 163815144877883771827622136443494841236957740113775185207890005927386124398306976940460205078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH2)) = N3.frac (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341) (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341 : Int) * 491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 = (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341 : Int) * 491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH2)) = q11EdgeS004G014082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 1 4 q11EdgeS004G014082F02LogH2 q11EdgeS004G014082F02LogH1 q11EdgeS004G014082F02LogH2_exact hBridge32
theorem q11EdgeS004G014082F02LogH0_exact : hsum (q11EdgeS004G014082F02LogY ^ 2) 0 6 = q11EdgeS004G014082F02LogH0 := by
  have hBridge1 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt2 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge6 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge8 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F02LogH0 = N3.frac (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068) (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F02LogH1 = N3.frac (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341) (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375) := rfl
  have hInt19 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7452372504377417751369 : Int) * (167312651201152965329970393545372098805373950632554916063409864325539368227692235056095839747341 : Int) * (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) = (415625400481987232171687205688877982873726135446473997120630161656692927053981088020311339957642620308487071105619943 : Int) * 214766149718744417655625 * 491445434633651315482866409330484523710873220341325555623670017782158373194920930821380615234375 := rfl
  have hBridge23 : ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH1) = N3.frac (415625400481987232171687205688877982873726135446473997120630161656692927053981088020311339957642620308487071105619943) (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 + (415625400481987232171687205688877982873726135446473997120630161656692927053981088020311339957642620308487071105619943 : Int) * 1) * (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) = (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068 : Int) * 1 * 35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH1)) = N3.frac (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068) (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068 : Int) * 35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 = (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068 : Int) * 35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F02LogY ^ 2) * q11EdgeS004G014082F02LogH1)) = q11EdgeS004G014082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 0 5 q11EdgeS004G014082F02LogH1 q11EdgeS004G014082F02LogH0 q11EdgeS004G014082F02LogH1_exact hBridge32
theorem q11EdgeS004G014082F02LogP0_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F02LogP0 := by
  have hBridge1 : q11EdgeS004G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082F02LogP1_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F02LogP1 := by
  have hBridge1 : q11EdgeS004G014082F02LogP1 = N3.frac (7452372504377417751369) (214766149718744417655625) := rfl
  have hBridge2 : q11EdgeS004G014082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt4 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge8 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge10 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7452372504377417751369 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 1 * 214766149718744417655625 := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogP0 * (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7452372504377417751369 : Int) * 214766149718744417655625 = (7452372504377417751369 : Int) * 214766149718744417655625 := rfl
  have hBridge19 : (q11EdgeS004G014082F02LogP0 * (q11EdgeS004G014082F02LogY ^ 2)) = q11EdgeS004G014082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 0 q11EdgeS004G014082F02LogP0 q11EdgeS004G014082F02LogP1 q11EdgeS004G014082F02LogP0_exact hBridge19
theorem q11EdgeS004G014082F02LogP2_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F02LogP2 := by
  have hBridge1 : q11EdgeS004G014082F02LogP2 = N3.frac (55537855944000545361790132075000432301374161) (46124499065014142906885916787373506221094140625) := rfl
  have hBridge2 : q11EdgeS004G014082F02LogP1 = N3.frac (7452372504377417751369) (214766149718744417655625) := rfl
  have hBridge3 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt4 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge8 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge10 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge9.trans hBridge8
  have hInt11 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46124499065014142906885916787373506221094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7452372504377417751369 : Int) * (7452372504377417751369 : Int) * (46124499065014142906885916787373506221094140625 : Int) = (55537855944000545361790132075000432301374161 : Int) * 214766149718744417655625 * 214766149718744417655625 := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogP1 * (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (55537855944000545361790132075000432301374161) (46124499065014142906885916787373506221094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46124499065014142906885916787373506221094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46124499065014142906885916787373506221094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55537855944000545361790132075000432301374161 : Int) * 46124499065014142906885916787373506221094140625 = (55537855944000545361790132075000432301374161 : Int) * 46124499065014142906885916787373506221094140625 := rfl
  have hBridge19 : (q11EdgeS004G014082F02LogP1 * (q11EdgeS004G014082F02LogY ^ 2)) = q11EdgeS004G014082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 1 q11EdgeS004G014082F02LogP1 q11EdgeS004G014082F02LogP2 q11EdgeS004G014082F02LogP1_exact hBridge19
theorem q11EdgeS004G014082F02LogP3_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F02LogP3 := by
  have hBridge1 : q11EdgeS004G014082F02LogP3 = N3.frac (413888790589143600721449649110818201691114424071356693573338976409) (9905981071898914322788563870622960745910294032343639346836486572265625) := rfl
  have hBridge2 : q11EdgeS004G014082F02LogP2 = N3.frac (55537855944000545361790132075000432301374161) (46124499065014142906885916787373506221094140625) := rfl
  have hBridge3 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt4 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge8 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge10 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge9.trans hBridge8
  have hInt11 : (46124499065014142906885916787373506221094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9905981071898914322788563870622960745910294032343639346836486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55537855944000545361790132075000432301374161 : Int) * (7452372504377417751369 : Int) * (9905981071898914322788563870622960745910294032343639346836486572265625 : Int) = (413888790589143600721449649110818201691114424071356693573338976409 : Int) * 46124499065014142906885916787373506221094140625 * 214766149718744417655625 := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogP2 * (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (413888790589143600721449649110818201691114424071356693573338976409) (9905981071898914322788563870622960745910294032343639346836486572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9905981071898914322788563870622960745910294032343639346836486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9905981071898914322788563870622960745910294032343639346836486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413888790589143600721449649110818201691114424071356693573338976409 : Int) * 9905981071898914322788563870622960745910294032343639346836486572265625 = (413888790589143600721449649110818201691114424071356693573338976409 : Int) * 9905981071898914322788563870622960745910294032343639346836486572265625 := rfl
  have hBridge19 : (q11EdgeS004G014082F02LogP2 * (q11EdgeS004G014082F02LogY ^ 2)) = q11EdgeS004G014082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 2 q11EdgeS004G014082F02LogP2 q11EdgeS004G014082F02LogP3 q11EdgeS004G014082F02LogP2_exact hBridge19
theorem q11EdgeS004G014082F02LogP4_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F02LogP4 := by
  have hBridge1 : q11EdgeS004G014082F02LogP4 = N3.frac (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921) (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625) := rfl
  have hBridge2 : q11EdgeS004G014082F02LogP3 = N3.frac (413888790589143600721449649110818201691114424071356693573338976409) (9905981071898914322788563870622960745910294032343639346836486572265625) := rfl
  have hBridge3 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt4 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge8 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge10 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge9.trans hBridge8
  have hInt11 : (9905981071898914322788563870622960745910294032343639346836486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413888790589143600721449649110818201691114424071356693573338976409 : Int) * (7452372504377417751369 : Int) * (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 : Int) = (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921 : Int) * 9905981071898914322788563870622960745910294032343639346836486572265625 * 214766149718744417655625 := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogP3 * (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921) (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921 : Int) * 2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 = (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921 : Int) * 2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 := rfl
  have hBridge19 : (q11EdgeS004G014082F02LogP3 * (q11EdgeS004G014082F02LogY ^ 2)) = q11EdgeS004G014082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 3 q11EdgeS004G014082F02LogP3 q11EdgeS004G014082F02LogP4 q11EdgeS004G014082F02LogP3_exact hBridge19
theorem q11EdgeS004G014082F02LogP5_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F02LogP5 := by
  have hBridge1 : q11EdgeS004G014082F02LogP5 = N3.frac (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849) (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625) := rfl
  have hBridge2 : q11EdgeS004G014082F02LogP4 = N3.frac (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921) (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625) := rfl
  have hBridge3 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt4 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge8 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge10 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge9.trans hBridge8
  have hInt11 : (2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3084453442856556707585075434581635107918946511041191076202997824551512628101488918453921 : Int) * (7452372504377417751369 : Int) * (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 : Int) = (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849 : Int) * 2127469413998490543215871901863569366713736884594482924777792284771248368809181518707275390625 * 214766149718744417655625 := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogP4 * (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849) (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849 : Int) * 456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 = (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849 : Int) * 456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 := rfl
  have hBridge19 : (q11EdgeS004G014082F02LogP4 * (q11EdgeS004G014082F02LogY ^ 2)) = q11EdgeS004G014082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 4 q11EdgeS004G014082F02LogP4 q11EdgeS004G014082F02LogP5 q11EdgeS004G014082F02LogP4_exact hBridge19
theorem q11EdgeS004G014082F02LogP6_exact : (q11EdgeS004G014082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F02LogP6 := by
  have hBridge1 : q11EdgeS004G014082F02LogP6 = N3.frac (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281) (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625) := rfl
  have hBridge2 : q11EdgeS004G014082F02LogP5 = N3.frac (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849) (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625) := rfl
  have hBridge3 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hInt4 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge8 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge10 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge9.trans hBridge8
  have hInt11 : (456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22986496028576465906329076378036821458400270823224139225013943976975513406791344414352370558511934671861167849 : Int) * (7452372504377417751369 : Int) * (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 : Int) = (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281 : Int) * 456908414688849270823889742957010233930996449780641213461734785870359395914128584519838860637956830620670318603515625 * 214766149718744417655625 := rfl
  have hBridge15 : (q11EdgeS004G014082F02LogP5 * (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281) (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281 : Int) * 98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 = (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281 : Int) * 98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 := rfl
  have hBridge19 : (q11EdgeS004G014082F02LogP5 * (q11EdgeS004G014082F02LogY ^ 2)) = q11EdgeS004G014082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02LogY ^ 2) 5 q11EdgeS004G014082F02LogP5 q11EdgeS004G014082F02LogP6 q11EdgeS004G014082F02LogP5_exact hBridge19
def q11EdgeS004G014082F02LogPositive : QI := ⟨((849036350311 : Rat) / 274877906944), ((424518175341 : Rat) / 137438953472)⟩
theorem q11EdgeS004G014082F02LogPositive_exact : logPos q11EdgeS004G014082F02LogArgument q11EdgeS004G014082F02LogK = q11EdgeS004G014082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082F02LogArgument q11EdgeS004G014082F02LogK q11EdgeS004G014082F02LogDown q11EdgeS004G014082F02LogUp q11EdgeS004G014082F02LogY q11EdgeS004G014082F02LogH0 q11EdgeS004G014082F02LogP6 q11EdgeS004G014082F02LogPositive
    q11EdgeS004G014082F02LogDown_exact q11EdgeS004G014082F02LogUp_exact q11EdgeS004G014082F02LogY_exact q11EdgeS004G014082F02LogH0_exact q11EdgeS004G014082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F02LogDown = N3.frac (188550781981) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G014082F02LogUp = N3.frac (754203127925) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082F02LogY = N3.frac (-86327124963) (463428688925) := rfl
  have hBridge7 : q11EdgeS004G014082F02LogH0 = N3.frac (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068) (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125) := rfl
  have hBridge8 : q11EdgeS004G014082F02LogP6 = N3.frac (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281) (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188550781981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188550781980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463428688925 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463428688924 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86327124963 : Int) * 1 < (0 : Int) * 463428688925 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86327124962 rfl
  have hBridge16 : q11EdgeS004G014082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082F02LogY) = N3.frac (86327124963) (463428688925) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86327124963) (463428688925))
  have hInt18 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86327124963 : Int) * (35597573331523381085611197413378665995560452768555847433674208673674366412441882096047903609080318578100101603576323068 : Int) * (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) = (-3073036161369975146133828440336802467436986009371979958451156266402425517656720353680439743295255363395497946254929929199295546484 : Int) * 463428688925 * 35181947931041393853439510207689788012686726633109373436553578512017673485387901008027592269122675957791614532470703125 := rfl
  have hBridge22 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0) = N3.frac (-3073036161369975146133828440336802467436986009371979958451156266402425517656720353680439743295255363395497946254929929199295546484) (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3073036161369975146133828440336802467436986009371979958451156266402425517656720353680439743295255363395497946254929929199295546484 : Int) * (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) = (-6146072322739950292267656880673604934873972018743959916902312532804851035313440707360879486590510726790995892509859858398591092968 : Int) * 1 * 16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) = N3.frac (-6146072322739950292267656880673604934873972018743959916902312532804851035313440707360879486590510726790995892509859858398591092968) (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45475544025984088941795265395554420835809333358997253731707540361404287626525102614619470313931247642003329164912935309531343387802775204181671142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86327124963 : Int) * (171303930975343964424778026903837130328080670242662577179603658239594078247515421358279091099710755011030642809820092743719858535281 : Int) * (45475544025984088941795265395554420835809333358997253731707540361404287626525102614619470313931247642003329164912935309531343387802775204181671142578125 : Int) = (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * 463428688925 * 98128460996819563573796642235045506652778128628017704313530033063876716761304901371173716689709031789638527426461992012143194675445556640625 := rfl
  have hBridge32 : ((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) = N3.frac (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603) (45475544025984088941795265395554420835809333358997253731707540361404287626525102614619470313931247642003329164912935309531343387802775204181671142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463428688925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86327124963 : Int) * (-86327124963 : Int) * (214766149718744417655625 : Int) = (7452372504377417751369 : Int) * 463428688925 * 463428688925 := rfl
  have hBridge37 : (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) = N3.frac (7452372504377417751369) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082F02LogY ^ 2) = (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogY) := pow_two q11EdgeS004G014082F02LogY
  have hBridge39 : (q11EdgeS004G014082F02LogY ^ 2) = N3.frac (7452372504377417751369) (214766149718744417655625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214766149718744417655625 - (7452372504377417751369 : Int) * 1) * (214766149718744417655625 : Int) = (207313777214366999904256 : Int) * 1 * 214766149718744417655625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2)) = N3.frac (207313777214366999904256) (214766149718744417655625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45475544025984088941795265395554420835809333358997253731707540361404287626525102614619470313931247642003329164912935309531343387802775204181671142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214766149718744417655625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43897545377851366479437488240110637346115560835096977514437089034441524632796053667780247367885881170933880962703858526862266859520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207313777214366999904256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * 214766149718744417655625 * (43897545377851366479437488240110637346115560835096977514437089034441524632796053667780247367885881170933880962703858526862266859520000000000000000000000 : Int) = (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * 45475544025984088941795265395554420835809333358997253731707540361404287626525102614619470313931247642003329164912935309531343387802775204181671142578125 * (207313777214366999904256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))) = N3.frac (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603) (43897545377851366479437488240110637346115560835096977514437089034441524632796053667780247367885881170933880962703858526862266859520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43897545377851366479437488240110637346115560835096977514437089034441524632796053667780247367885881170933880962703858526862266859520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * (21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 : Int) = (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * 1 * 43897545377851366479437488240110637346115560835096977514437089034441524632796053667780247367885881170933880962703858526862266859520000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2)))) = N3.frac (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603) (21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G014082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G014082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754203127925 : Int) * 274877906944 - (188550781981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G014082F02LogUp - q11EdgeS004G014082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754203127924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188550781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (754203127924 : Int) = (1 : Int) * 1099511627776 * (188550781981 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082F02LogUp - q11EdgeS004G014082F02LogDown) / q11EdgeS004G014082F02LogDown) = N3.frac (1) (754203127924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6146072322739950292267656880673604934873972018743959916902312532804851035313440707360879486590510726790995892509859858398591092968 : Int) * 21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 - (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * 16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625) * (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 : Int) = (-127416547053727625072070053158267877288892137272989698519653911619438707783692518109398614387200599391364229738640600921997682332926545391069884521809067 : Int) * 16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 * 21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) = N3.frac (-127416547053727625072070053158267877288892137272989698519653911619438707783692518109398614387200599391364229738640600921997682332926545391069884521809067) (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-127416547053727625072070053158267877288892137272989698519653911619438707783692518109398614387200599391364229738640600921997682332926545391069884521809067 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000) * (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 : Int) = (1044040655714429824827161521704140515890566143519922535862186237638030065722936391607909218247948773718289489271947440865652925908199508700174239454034773 : Int) * 338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogK : Rat) * L2.lo)) = N3.frac (1044040655714429824827161521704140515890566143519922535862186237638030065722936391607909218247948773718289489271947440865652925908199508700174239454034773) (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6146072322739950292267656880673604934873972018743959916902312532804851035313440707360879486590510726790995892509859858398591092968 : Int) * 21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 + (14788175855961644888805639142064123934031537207983127834027277099661382587268063823865758291994791440992320745265556589835353761239885031319603 : Int) * 16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625) * (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) = (-637082732991259043542256952915270958566585600524091762568867871656992865570609672107711243060676219989623266780385609839092696829988247724407127785826473 : Int) * 16304324003510129463404025817343832911830590990331756427830246560341402779762050109207912985503987479106986561141874790191650390625 * 21948772688925683239718744120055318673057780417548488757218544517220762316398026833890123683942940585466940481351929263431133429760000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) = N3.frac (-637082732991259043542256952915270958566585600524091762568867871656992865570609672107711243060676219989623266780385609839092696829988247724407127785826473) (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754203127924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-637082732991259043542256952915270958566585600524091762568867871656992865570609672107711243060676219989623266780385609839092696829988247724407127785826473 : Int) * 754203127924 + (1 : Int) * 1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000) * (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) = (-637082732989018194314146111467269476335538194701896535695401402983464267387688622010628315192485461118034359634774154141005789417508247724407127785826473 : Int) * 1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 * 754203127924 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogUp - q11EdgeS004G014082F02LogDown) / q11EdgeS004G014082F02LogDown)) = N3.frac (-637082732989018194314146111467269476335538194701896535695401402983464267387688622010628315192485461118034359634774154141005789417508247724407127785826473) (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-637082732989018194314146111467269476335538194701896535695401402983464267387688622010628315192485461118034359634774154141005789417508247724407127785826473 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000) * (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Int) = (5220203280851769055190462040330008877609044925748885933902926588764635768316985066215040841475074644761281933036484086922652023873442515498234478463850327 : Int) * 1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogUp - q11EdgeS004G014082F02LogDown) / q11EdgeS004G014082F02LogDown)) + ((q11EdgeS004G014082F02LogK : Rat) * L2.hi)) = N3.frac (5220203280851769055190462040330008877609044925748885933902926588764635768316985066215040841475074644761281933036484086922652023873442515498234478463850327) (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3396145401244 : Int) * 338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 ≤ (1044040655714429824827161521704140515890566143519922535862186237638030065722936391607909218247948773718289489271947440865652925908199508700174239454034773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44238065082417241971938593092014284095485269427255480606110631886625627408593757234743886728691627265199497607538017582317760721875956928574792136654848 rfl
  have hInt115 : (1044040655714429824827161521704140515890566143519922535862186237638030065722936391607909218247948773718289489271947440865652925908199508700174239454034773 : Int) * 1099511627776 < ((3396145401244 : Int)+1) * 338011099409455521891668659448851907565089818430246726861165585565199739672529613241907904732721285016190883412819710656839454818304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293773034327038279919730066356837623469604549002991246255054953678574112263935856007164018004029657750991385805281693074521694096428043071425207863345151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogK : Rat) * L2.lo))) = N3.frac (3396145401244) 1099511627776 := root129_rdn_cert (3396145401244 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3396145402728 : Int)-1) * 1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 < (5220203280851769055190462040330008877609044925748885933902926588764635768316985066215040841475074644761281933036484086922652023873442515498234478463850327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337509308815378122959343863331048357282743234722927353045387534167445791418332902817706612799356815721946591667981471448799376652859069914489012199882751 rfl
  have hInt119 : (5220203280851769055190462040330008877609044925748885933902926588764635768316985066215040841475074644761281933036484086922652023873442515498234478463850327 : Int) * 1099511627776 ≤ (3396145402728 : Int) * 1690055497047277609458343297244259537825449092151233634305827927825998698362648066209539523663606425080954417064098553284197274091520000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352546188231899486498999433913211180542705857428306281260440393658552906944315163391832910864249609359007825396117081835397897438660930085510987800117248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogUp - q11EdgeS004G014082F02LogDown) / q11EdgeS004G014082F02LogDown)) + ((q11EdgeS004G014082F02LogK : Rat) * L2.hi))) = N3.frac (3396145402728) 1099511627776 := root129_rup_cert (3396145402728 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082F02LogPositive.lo = N3.frac (849036350311) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G014082F02LogPositive.hi = N3.frac (424518175341) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3396145401244 : Int) * 274877906944 = (849036350311 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogK : Rat) * L2.lo))) = q11EdgeS004G014082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3396145402728 : Int) * 137438953472 = (424518175341 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082F02LogY * q11EdgeS004G014082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F02LogY) * q11EdgeS004G014082F02LogP6) / ((1 : Rat) - (q11EdgeS004G014082F02LogY ^ 2))))) + ((q11EdgeS004G014082F02LogUp - q11EdgeS004G014082F02LogDown) / q11EdgeS004G014082F02LogDown)) + ((q11EdgeS004G014082F02LogK : Rat) * L2.hi))) = q11EdgeS004G014082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082F02LogValue : QI := ⟨((849036350311 : Rat) / 274877906944), ((424518175341 : Rat) / 137438953472)⟩
theorem q11EdgeS004G014082F02LogValue_exact : logI q11EdgeS004G014082F02LogArgument = q11EdgeS004G014082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082F02LogArgument q11EdgeS004G014082F02LogK q11EdgeS004G014082F02LogPositive q11EdgeS004G014082F02LogValue q11EdgeS004G014082F02LogK_exact q11EdgeS004G014082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F02LogArgument = N3.frac (689251672557531595874183189951134602401830681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (689251672557531595874183189951134602401830681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689251672557531595874183189951134602401830680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F02LogPositive.lo = N3.frac (849036350311) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G014082F02LogPositive.hi = N3.frac (424518175341) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G014082F02LogValue.lo = N3.frac (849036350311) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G014082F02LogValue.hi = N3.frac (424518175341) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (849036350311 : Int) * 274877906944 = (849036350311 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G014082F02LogPositive.lo = q11EdgeS004G014082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (424518175341 : Int) * 137438953472 = (424518175341 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G014082F02LogPositive.hi = q11EdgeS004G014082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082F02AtanMagnitude : Rat := ((25950416508979679409541 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082F02AtanReduced : Rat := ((3978386050650000000000 : Rat) / 25950416508979679409541)
def q11EdgeS004G014082F02AtanRatio : Rat := ((-590404253316451729973 : Rat) / 6340003063915806919892)
def q11EdgeS004G014082F02AtanDown : Rat := ((-51195270339 : Rat) / 549755813888)
def q11EdgeS004G014082F02AtanUp : Rat := ((-102390540677 : Rat) / 1099511627776)
def q11EdgeS004G014082F02AtanIndex : Nat := 1
theorem q11EdgeS004G014082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082F02AtanArgument = q11EdgeS004G014082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082F02AtanArgument = N3.frac (25950416508979679409541) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (25950416508979679409541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25950416508979679409541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082F02AtanMagnitude = N3.frac (25950416508979679409541) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25950416508979679409541 : Int) * 3978386050650000000000 = (25950416508979679409541 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082F02AtanArgument = q11EdgeS004G014082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082F02AtanMagnitude = q11EdgeS004G014082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G014082F02AtanMagnitude = N3.frac (25950416508979679409541) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (25950416508979679409541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21972030458329679409540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (25950416508979679409541 : Int) = (3978386050650000000000 : Int) * 1 * (25950416508979679409541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082F02AtanMagnitude) = N3.frac (3978386050650000000000) (25950416508979679409541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082F02AtanReduced = N3.frac (3978386050650000000000) (25950416508979679409541) := rfl
  have hInt14 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 25950416508979679409541 = (3978386050650000000000 : Int) * 25950416508979679409541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082F02AtanMagnitude) = q11EdgeS004G014082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082F02AtanIndex_exact : atIdx q11EdgeS004G014082F02AtanReduced = q11EdgeS004G014082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G014082F02AtanReduced = N3.frac (3978386050650000000000) (25950416508979679409541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (25950416508979679409541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25950416508979679409540 rfl
  have hInt12 : (1 : Int) * 25950416508979679409541 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5876671896220320590459 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (25950416508979679409541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25950416508979679409540 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3978386050650000000000 : Int) * 8 < (3 : Int) * 25950416508979679409541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46024161121739038228622 rfl
  have hBridge25 : q11EdgeS004G014082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G014082F02AtanIndex]
theorem q11EdgeS004G014082F02AtanRatio_exact : (q11EdgeS004G014082F02AtanReduced - (q11EdgeS004G014082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082F02AtanReduced * ((q11EdgeS004G014082F02AtanIndex : Rat) / 4)) = q11EdgeS004G014082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G014082F02AtanReduced = N3.frac (3978386050650000000000) (25950416508979679409541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G014082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G014082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103801666035918717638164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 4 - (1 : Int) * 25950416508979679409541) * (103801666035918717638164 : Int) = (-10036872306379679409541 : Int) * 25950416508979679409541 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082F02AtanReduced - ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10036872306379679409541) (103801666035918717638164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (1 : Int) * (25950416508979679409541 : Int) = (994596512662500000000 : Int) * 25950416508979679409541 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082F02AtanReduced * ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (994596512662500000000) (25950416508979679409541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 25950416508979679409541 + (994596512662500000000 : Int) * 1) * (25950416508979679409541 : Int) = (26945013021642179409541 : Int) * 1 * 25950416508979679409541 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082F02AtanReduced * ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26945013021642179409541) (25950416508979679409541) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (103801666035918717638164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25950416508979679409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6340003063915806919892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26945013021642179409541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10036872306379679409541 : Int) * 25950416508979679409541 * (6340003063915806919892 : Int) = (-590404253316451729973 : Int) * 103801666035918717638164 * (26945013021642179409541 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F02AtanReduced - ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F02AtanReduced * ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-590404253316451729973) (6340003063915806919892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082F02AtanRatio = N3.frac (-590404253316451729973) (6340003063915806919892) := rfl
  have hInt35 : (6340003063915806919892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6340003063915806919892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-590404253316451729973 : Int) * 6340003063915806919892 = (-590404253316451729973 : Int) * 6340003063915806919892 := rfl
  have hBridge38 : ((q11EdgeS004G014082F02AtanReduced - ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F02AtanReduced * ((q11EdgeS004G014082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082F02AtanDown_exact : rdn q11EdgeS004G014082F02AtanRatio = q11EdgeS004G014082F02AtanDown := by
  have hBridge1 : q11EdgeS004G014082F02AtanRatio = N3.frac (-590404253316451729973) (6340003063915806919892) := rfl
  have hInt2 : 0 < (6340003063915806919892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-102390540678 : Int) * 6340003063915806919892 ≤ (-590404253316451729973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4670374335251274836728 rfl
  have hInt4 : (-590404253316451729973 : Int) * 1099511627776 < ((-102390540678 : Int)+1) * 6340003063915806919892 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1669628728664532083163 rfl
  have hBridge5 : (rdn q11EdgeS004G014082F02AtanRatio) = N3.frac (-102390540678) 1099511627776 := root129_rdn_cert (-102390540678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102390540678 : Int) * 549755813888 = (-51195270339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082F02AtanRatio) = q11EdgeS004G014082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082F02AtanUp_exact : rup q11EdgeS004G014082F02AtanRatio = q11EdgeS004G014082F02AtanUp := by
  have hBridge1 : q11EdgeS004G014082F02AtanRatio = N3.frac (-590404253316451729973) (6340003063915806919892) := rfl
  have hInt2 : 0 < (6340003063915806919892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-102390540677 : Int)-1) * 6340003063915806919892 < (-590404253316451729973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4670374335251274836727 rfl
  have hInt4 : (-590404253316451729973 : Int) * 1099511627776 ≤ (-102390540677 : Int) * 6340003063915806919892 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1669628728664532083164 rfl
  have hBridge5 : (rup q11EdgeS004G014082F02AtanRatio) = N3.frac (-102390540677) 1099511627776 := root129_rup_cert (-102390540677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F02AtanUp = N3.frac (-102390540677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102390540677 : Int) * 1099511627776 = (-102390540677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082F02AtanRatio) = q11EdgeS004G014082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082F02AtanH0 : Rat := ((968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G014082F02AtanH1 : Rat := ((3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G014082F02AtanH2 : Rat := ((2112658607301603018561616500298757643226521252027159292984833982682797013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G014082F02AtanH3 : Rat := ((998053304336554808429726724053964258934779341111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G014082F02AtanH4 : Rat := ((3300957402594480591867695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G014082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F02AtanP1 : Rat := ((2620955705083293174921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G014082F02AtanP2 : Rat := ((6869408808008662469000453501598420303356241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G014082F02AtanP3 : Rat := ((18004416205899728456995447881315308826606334671729634264990031961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G014082F02AtanP4 : Rat := ((47188777371546992945701559518118444839409863512658743837008149576768457503448953650081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G014082F02AtanP5 : Rat := ((123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G014082F02AtanP6 : Rat := ((324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G014082F02AtanH6_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 6 0 = q11EdgeS004G014082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082F02AtanH5_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 5 1 = q11EdgeS004G014082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2620955705083293174921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH6)) = q11EdgeS004G014082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F02AtanDown ^ 2) 5 0 q11EdgeS004G014082F02AtanH6 q11EdgeS004G014082F02AtanH5 q11EdgeS004G014082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f42911c169663408 : q11EdgeS004G014082F02AtanH4 = N3.frac (3300957402594480591867695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanH4_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 4 2 = q11EdgeS004G014082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH4 = N3.frac (3300957402594480591867695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f42911c169663408
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2620955705083293174921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2620955705083293174921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH5) = N3.frac (-2620955705083293174921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2620955705083293174921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300957402594480591867695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH5)) = N3.frac (3300957402594480591867695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300957402594480591867695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300957402594480591867695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH5)) = q11EdgeS004G014082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F02AtanDown ^ 2) 4 1 q11EdgeS004G014082F02AtanH5 q11EdgeS004G014082F02AtanH4 q11EdgeS004G014082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ab0eafbdaecfd32 : q11EdgeS004G014082F02AtanH3 = N3.frac (998053304336554808429726724053964258934779341111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanH3_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 3 3 = q11EdgeS004G014082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH3 = N3.frac (998053304336554808429726724053964258934779341111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4ab0eafbdaecfd32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F02AtanH4 = N3.frac (3300957402594480591867695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f42911c169663408
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2620955705083293174921 : Int) * (3300957402594480591867695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-961295904062992547900942634068616725524897455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH4) = N3.frac (-961295904062992547900942634068616725524897455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-961295904062992547900942634068616725524897455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998053304336554808429726724053964258934779341111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH4)) = N3.frac (998053304336554808429726724053964258934779341111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998053304336554808429726724053964258934779341111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998053304336554808429726724053964258934779341111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH4)) = q11EdgeS004G014082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F02AtanDown ^ 2) 3 2 q11EdgeS004G014082F02AtanH4 q11EdgeS004G014082F02AtanH3 q11EdgeS004G014082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63d0d634fb803113 : q11EdgeS004G014082F02AtanH2 = N3.frac (2112658607301603018561616500298757643226521252027159292984833982682797013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanH2_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 2 4 = q11EdgeS004G014082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH2 = N3.frac (2112658607301603018561616500298757643226521252027159292984833982682797013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63d0d634fb803113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F02AtanH3 = N3.frac (998053304336554808429726724053964258934779341111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4ab0eafbdaecfd32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2620955705083293174921 : Int) * (998053304336554808429726724053964258934779341111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2615853501978125593657661056513239225684062280263953201044695649477231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH3) = N3.frac (-2615853501978125593657661056513239225684062280263953201044695649477231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2615853501978125593657661056513239225684062280263953201044695649477231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112658607301603018561616500298757643226521252027159292984833982682797013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH3)) = N3.frac (2112658607301603018561616500298757643226521252027159292984833982682797013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112658607301603018561616500298757643226521252027159292984833982682797013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112658607301603018561616500298757643226521252027159292984833982682797013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH3)) = q11EdgeS004G014082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F02AtanDown ^ 2) 2 3 q11EdgeS004G014082F02AtanH3 q11EdgeS004G014082F02AtanH2 q11EdgeS004G014082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34f1c5c79ae91b90 : q11EdgeS004G014082F02AtanH1 = N3.frac (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanH1_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 1 5 = q11EdgeS004G014082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH1 = N3.frac (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34f1c5c79ae91b90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F02AtanH2 = N3.frac (2112658607301603018561616500298757643226521252027159292984833982682797013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63d0d634fb803113
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2620955705083293174921 : Int) * (2112658607301603018561616500298757643226521252027159292984833982682797013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5537184629700461130070618328508917382402809751940578309363789210223664501699052461461345310973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH2) = N3.frac (-5537184629700461130070618328508917382402809751940578309363789210223664501699052461461345310973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5537184629700461130070618328508917382402809751940578309363789210223664501699052461461345310973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH2)) = N3.frac (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH2)) = q11EdgeS004G014082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F02AtanDown ^ 2) 1 4 q11EdgeS004G014082F02AtanH2 q11EdgeS004G014082F02AtanH1 q11EdgeS004G014082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e534b36dd766c65e : q11EdgeS004G014082F02AtanH0 = N3.frac (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanH0_exact : hsum (-q11EdgeS004G014082F02AtanDown ^ 2) 0 6 = q11EdgeS004G014082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge8 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (-2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F02AtanH0 = N3.frac (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e534b36dd766c65e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F02AtanH1 = N3.frac (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34f1c5c79ae91b90
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2620955705083293174921 : Int) * (3195712699351329795211676257808526232704515168819613094875076675383214140969694294798586290124041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2791940477057332894320285322127610962004108292867559129922842784421680031392391894736432020830648268310239733933458587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH1) = N3.frac (-2791940477057332894320285322127610962004108292867559129922842784421680031392391894736432020830648268310239733933458587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2791940477057332894320285322127610962004108292867559129922842784421680031392391894736432020830648268310239733933458587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH1)) = N3.frac (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F02AtanDown ^ 2)) * q11EdgeS004G014082F02AtanH1)) = q11EdgeS004G014082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F02AtanDown ^ 2) 0 5 q11EdgeS004G014082F02AtanH1 q11EdgeS004G014082F02AtanH0 q11EdgeS004G014082F02AtanH1_exact hBridge33
theorem q11EdgeS004G014082F02AtanP0_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_145b88ab9d670a82 : q11EdgeS004G014082F02AtanP1 = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanP1_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP1 = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_145b88ab9d670a82
  have hBridge2 : q11EdgeS004G014082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge10 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2620955705083293174921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02AtanP0 * (q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2620955705083293174921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2620955705083293174921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F02AtanP0 * (q11EdgeS004G014082F02AtanDown ^ 2)) = q11EdgeS004G014082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02AtanDown ^ 2) 0 q11EdgeS004G014082F02AtanP0 q11EdgeS004G014082F02AtanP1 q11EdgeS004G014082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48bf0248d41b3c33 : q11EdgeS004G014082F02AtanP2 = N3.frac (6869408808008662469000453501598420303356241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanP2_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP2 = N3.frac (6869408808008662469000453501598420303356241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_48bf0248d41b3c33
  have hBridge2 : q11EdgeS004G014082F02AtanP1 = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_145b88ab9d670a82
  have hBridge3 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge10 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2620955705083293174921 : Int) * (2620955705083293174921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6869408808008662469000453501598420303356241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02AtanP1 * (q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (6869408808008662469000453501598420303356241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6869408808008662469000453501598420303356241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6869408808008662469000453501598420303356241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F02AtanP1 * (q11EdgeS004G014082F02AtanDown ^ 2)) = q11EdgeS004G014082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02AtanDown ^ 2) 1 q11EdgeS004G014082F02AtanP1 q11EdgeS004G014082F02AtanP2 q11EdgeS004G014082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83a53543f9f819bc : q11EdgeS004G014082F02AtanP3 = N3.frac (18004416205899728456995447881315308826606334671729634264990031961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanP3_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP3 = N3.frac (18004416205899728456995447881315308826606334671729634264990031961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83a53543f9f819bc
  have hBridge2 : q11EdgeS004G014082F02AtanP2 = N3.frac (6869408808008662469000453501598420303356241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_48bf0248d41b3c33
  have hBridge3 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge10 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6869408808008662469000453501598420303356241 : Int) * (2620955705083293174921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18004416205899728456995447881315308826606334671729634264990031961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02AtanP2 * (q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (18004416205899728456995447881315308826606334671729634264990031961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18004416205899728456995447881315308826606334671729634264990031961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18004416205899728456995447881315308826606334671729634264990031961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F02AtanP2 * (q11EdgeS004G014082F02AtanDown ^ 2)) = q11EdgeS004G014082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02AtanDown ^ 2) 2 q11EdgeS004G014082F02AtanP2 q11EdgeS004G014082F02AtanP3 q11EdgeS004G014082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_490f3986575baf1b : q11EdgeS004G014082F02AtanP4 = N3.frac (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanP4_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP4 = N3.frac (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_490f3986575baf1b
  have hBridge2 : q11EdgeS004G014082F02AtanP3 = N3.frac (18004416205899728456995447881315308826606334671729634264990031961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83a53543f9f819bc
  have hBridge3 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge10 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18004416205899728456995447881315308826606334671729634264990031961 : Int) * (2620955705083293174921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02AtanP3 * (q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F02AtanP3 * (q11EdgeS004G014082F02AtanDown ^ 2)) = q11EdgeS004G014082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02AtanDown ^ 2) 3 q11EdgeS004G014082F02AtanP3 q11EdgeS004G014082F02AtanP4 q11EdgeS004G014082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d52eff0ed9dfdc9 : q11EdgeS004G014082F02AtanP5 = N3.frac (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanP5_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP5 = N3.frac (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d52eff0ed9dfdc9
  have hBridge2 : q11EdgeS004G014082F02AtanP4 = N3.frac (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_490f3986575baf1b
  have hBridge3 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge10 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47188777371546992945701559518118444839409863512658743837008149576768457503448953650081 : Int) * (2620955705083293174921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02AtanP4 * (q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F02AtanP4 * (q11EdgeS004G014082F02AtanDown ^ 2)) = q11EdgeS004G014082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02AtanDown ^ 2) 4 q11EdgeS004G014082F02AtanP4 q11EdgeS004G014082F02AtanP5 q11EdgeS004G014082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ceca2c47a724c66e : q11EdgeS004G014082F02AtanP6 = N3.frac (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanP6_exact : (q11EdgeS004G014082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G014082F02AtanP6 = N3.frac (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ceca2c47a724c66e
  have hBridge2 : q11EdgeS004G014082F02AtanP5 = N3.frac (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d52eff0ed9dfdc9
  have hBridge3 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51195270339 : Int) * (-51195270339 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2620955705083293174921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F02AtanDown ^ 2) = (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanDown) := pow_two q11EdgeS004G014082F02AtanDown
  have hBridge10 : (q11EdgeS004G014082F02AtanDown ^ 2) = N3.frac (2620955705083293174921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123679695267861498924547647938207461919584222701579729893712720012920674673714899494210499319275618158818601 : Int) * (2620955705083293174921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F02AtanP5 * (q11EdgeS004G014082F02AtanDown ^ 2)) = N3.frac (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F02AtanP5 * (q11EdgeS004G014082F02AtanDown ^ 2)) = q11EdgeS004G014082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F02AtanDown ^ 2) 5 q11EdgeS004G014082F02AtanP5 q11EdgeS004G014082F02AtanP6 q11EdgeS004G014082F02AtanP5_exact hBridge19
def q11EdgeS004G014082F02AtanSeries : QI := ⟨((-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739 : Rat) / (5005 * 2 ^ 507)), ((-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G014082F02AtanShifted : QI := ⟨((30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533 : Rat) / (477313995361328125 * 2 ^ 507)), ((30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G014082F02AtanPositive : QI := ⟨((283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909 : Rat) / (477313995361328125 * 2 ^ 507)), ((283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G014082F02AtanValue : QI := ⟨((1559848031313 : Rat) / 1099511627776), ((1559848031315 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c359178168c07524 : q11EdgeS004G014082F02AtanSeries.lo = N3.frac (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abb38b927fd8c230 : q11EdgeS004G014082F02AtanSeries.hi = N3.frac (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanSeries_exact : atser q11EdgeS004G014082F02AtanRatio = q11EdgeS004G014082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082F02AtanRatio q11EdgeS004G014082F02AtanDown q11EdgeS004G014082F02AtanUp q11EdgeS004G014082F02AtanH0 q11EdgeS004G014082F02AtanP6 q11EdgeS004G014082F02AtanSeries
    q11EdgeS004G014082F02AtanDown_exact q11EdgeS004G014082F02AtanUp_exact q11EdgeS004G014082F02AtanH0_exact q11EdgeS004G014082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F02AtanDown = N3.frac (-51195270339) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082F02AtanUp = N3.frac (-102390540677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082F02AtanH0 = N3.frac (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e534b36dd766c65e
  have hBridge7 : q11EdgeS004G014082F02AtanP6 = N3.frac (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ceca2c47a724c66e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-51195270339 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51195270338 rfl
  have hBridge11 : q11EdgeS004G014082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-51195270339 : Int) * (968073492202102634896235262745411033195160667331401046768323106696192904418298877570511088499533673121165073947226487653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-49560784141306452817736979489596013176099553310570722292931883749011936883788398575722578710130780270871703863373185854656780624367 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanH0) = N3.frac (-49560784141306452817736979489596013176099553310570722292931883749011936883788398575722578710130780270871703863373185854656780624367) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082F02AtanDown) = N3.frac (51195270339) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51195270339) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51195270339 : Int) * (324159002915264773248266486187499935412220758842551280674359896773997062324680978508547692386209257427352383841381586691801505521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) = N3.frac (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) / (13 : Rat)) = N3.frac (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-49560784141306452817736979489596013176099553310570722292931883749011936883788398575722578710130780270871703863373185854656780624367 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanH0) - (((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) / (13 : Rat))) = N3.frac (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-49560784141306452817736979489596013176099553310570722292931883749011936883788398575722578710130780270871703863373185854656780624367 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (16595407787067669176208537923482668635973681153292137550594521141124913591303874486676148133986594929417748943775625625943542750074796041619 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-194724762663504622703998362033039214992446623535535185879813309490560446814665071082979432537849514139897606203519053661354668569643897012597471843939696109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanH0) + (((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) / (13 : Rat))) = N3.frac (-194724762663504622703998362033039214992446623535535185879813309490560446814665071082979432537849514139897606203519053661354668569643897012597471843939696109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-102390540677 : Int) * 549755813888 - (-51195270339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G014082F02AtanUp - q11EdgeS004G014082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-194724762663504622703998362033039214992446623535535185879813309490560446814665071082979432537849514139897606203519053661354668569643897012597471843939696109 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanH0) + (((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F02AtanUp - q11EdgeS004G014082F02AtanDown)) = N3.frac (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082F02AtanSeries.lo = N3.frac (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c359178168c07524
  have hBridge53 : q11EdgeS004G014082F02AtanSeries.hi = N3.frac (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abb38b927fd8c230
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanH0) - (((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) / (13 : Rat))) = q11EdgeS004G014082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082F02AtanDown * q11EdgeS004G014082F02AtanH0) + (((-q11EdgeS004G014082F02AtanDown) * q11EdgeS004G014082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F02AtanUp - q11EdgeS004G014082F02AtanDown)) = q11EdgeS004G014082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_df854e00752ee77d : q11EdgeS004G014082F02AtanShifted.lo = N3.frac (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9323a71d117b8bd : q11EdgeS004G014082F02AtanShifted.hi = N3.frac (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanShifted_exact : atanS q11EdgeS004G014082F02AtanReduced = q11EdgeS004G014082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082F02AtanReduced q11EdgeS004G014082F02AtanRatio q11EdgeS004G014082F02AtanIndex q11EdgeS004G014082F02AtanSeries q11EdgeS004G014082F02AtanShifted
    q11EdgeS004G014082F02AtanIndex_exact q11EdgeS004G014082F02AtanRatio_exact q11EdgeS004G014082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082F02AtanSeries.lo = N3.frac (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c359178168c07524
  have hBridge9 : q11EdgeS004G014082F02AtanSeries.hi = N3.frac (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abb38b927fd8c230
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-194724762663517401167994404138304895566647705190384885614301344436474404595943737266444736521204254773960775881614705328041375801375873540515029436891742739 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G014082F02AtanSeries.lo) = N3.frac (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-194724762661597353234475468830150433970093742998392640261644586271560192837257235932492014699873179661646534753854144751410498629752329981558062924511231469 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G014082F02AtanSeries.hi) = N3.frac (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082F02AtanShifted.lo = N3.frac (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df854e00752ee77d
  have hBridge21 : q11EdgeS004G014082F02AtanShifted.hi = N3.frac (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9323a71d117b8bd
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G014082F02AtanSeries.lo) = q11EdgeS004G014082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G014082F02AtanSeries.hi) = q11EdgeS004G014082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c8e935799deb831 : q11EdgeS004G014082F02AtanPositive.lo = N3.frac (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d26fce6ee0755ed3 : q11EdgeS004G014082F02AtanPositive.hi = N3.frac (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G014082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F02AtanPositive_exact : atanP q11EdgeS004G014082F02AtanMagnitude = q11EdgeS004G014082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082F02AtanMagnitude q11EdgeS004G014082F02AtanReduced q11EdgeS004G014082F02AtanShifted q11EdgeS004G014082F02AtanPositive
    q11EdgeS004G014082F02AtanReduced_exact q11EdgeS004G014082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F02AtanMagnitude = N3.frac (25950416508979679409541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (25950416508979679409541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21972030458329679409540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082F02AtanShifted.lo = N3.frac (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df854e00752ee77d
  have hBridge24 : q11EdgeS004G014082F02AtanShifted.hi = N3.frac (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9323a71d117b8bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (30423298596844395416630176938018299828519387830300538375358853979558725119998760604463211250625708715332714884295795285060461738942066081683281537128018874899827175163811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F02AtanShifted.hi) = N3.frac (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (30423298596661285376183603182158960090458964753027788322486301366713469286167388067034647547852761735238274669027098017994920923372903357499278050604617299199890425149533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F02AtanShifted.lo) = N3.frac (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082F02AtanPositive.lo = N3.frac (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c8e935799deb831
  have hBridge46 : q11EdgeS004G014082F02AtanPositive.hi = N3.frac (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d26fce6ee0755ed3
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F02AtanShifted.hi) = q11EdgeS004G014082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F02AtanShifted.lo) = q11EdgeS004G014082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082F02AtanValue_exact : atanI q11EdgeS004G014082F02AtanArgument = q11EdgeS004G014082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082F02AtanArgument q11EdgeS004G014082F02AtanMagnitude q11EdgeS004G014082F02AtanPositive q11EdgeS004G014082F02AtanValue
    q11EdgeS004G014082F02AtanMagnitude_exact q11EdgeS004G014082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F02AtanArgument = N3.frac (25950416508979679409541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (25950416508979679409541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25950416508979679409541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F02AtanPositive.lo = N3.frac (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c8e935799deb831
  have hBridge10 : q11EdgeS004G014082F02AtanPositive.hi = N3.frac (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d26fce6ee0755ed3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1559848031313 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90165163039898399587454757428423225418114257743928226266730366839391132824142388718261528732393258007705684187763560715932707895755403768373454448701572440225656428560384 rfl
  have hInt13 : (283722927782014341155268811612673411013079907063524420363353471414763881680466485334781118552161391863642393975267099333133836430813414813052826481245122186074089379362909 : Int) * 1099511627776 < ((1559848031313 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109826536087545326723775887501046180793363933667760485541910664622048682251607075969125761454266291632677468327598233173241271218162520941488719386562427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G014082F02AtanPositive.lo) = N3.frac (1559848031313) 1099511627776 := root129_rdn_cert (1559848031313 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1559848031315 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91505083645462174789687217537872289922908445372002660150730298401661174695893082437435610873864291713262274527760921063435013782039131464350443900820171359772639003410431 rfl
  have hInt17 : (283722927782197451196715343864169969382696483365444517447283414984667581073341063029516881330313086167173770641469094348401293008959386506682699863338113385323336998553507 : Int) * 1099511627776 ≤ (1559848031315 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108486615481981551521543427391597116288569746039686051657910733059778640379856382249951679312795257927120877987600872825738965331878793245511729934443828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G014082F02AtanPositive.hi) = N3.frac (1559848031315) 1099511627776 := root129_rup_cert (1559848031315 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082F02AtanValue.lo = N3.frac (1559848031313) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G014082F02AtanValue.hi = N3.frac (1559848031315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1559848031313 : Int) * 1099511627776 = (1559848031313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082F02AtanPositive.lo) = q11EdgeS004G014082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1559848031315 : Int) * 1099511627776 = (1559848031315 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082F02AtanPositive.hi) = q11EdgeS004G014082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082F02 : EV := ⟨⟨((3879373848075 : Rat) / 1099511627776), ((1939686925757 : Rat) / 549755813888)⟩, ⟨((849036350311 : Rat) / 549755813888), ((424518175341 : Rat) / 274877906944)⟩, ⟨((1559848031313 : Rat) / 1099511627776), ((1559848031315 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G014082F02AtU_exact : edge q11EdgeS004G014082F02U q11EdgeS004G014082Y = q11EdgeS004G014082F02 := by
  refine q11Edge082_exact q11EdgeS004G014082F02U q11EdgeS004G014082Y q11EdgeS004G014082F02LogArgument q11EdgeS004G014082F02AtanArgument q11EdgeS004G014082F02LogValue q11EdgeS004G014082F02AtanValue q11EdgeS004G014082F02
    q11EdgeS004G014082F02LogArgument_exact q11EdgeS004G014082F02AtanArgument_exact q11EdgeS004G014082F02LogValue_exact q11EdgeS004G014082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F02U = N3.frac (25950416508979679409541) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (25950416508979679409541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25950416508979679409541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082F02LogValue.lo = N3.frac (849036350311) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G014082F02LogValue.hi = N3.frac (424518175341) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (849036350311 : Int) * (549755813888 : Int) = (849036350311 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) = N3.frac (849036350311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (424518175341 : Int) * (274877906944 : Int) = (424518175341 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) = N3.frac (424518175341) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082F02AtanValue.lo = N3.frac (1559848031313) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G014082F02AtanValue.hi = N3.frac (1559848031315) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((849036350311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (299280536423 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) - (1 : Rat)) = N3.frac (299280536423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25950416508979679409541 : Int) * (299280536423 : Int) * (3080629747083331055513459752960000 : Int) = (7766454573207713450093998384211843 : Int) * 5603632866192731045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) - (1 : Rat))) = N3.frac (7766454573207713450093998384211843) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (740535996895031503729197056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (1559848031313 : Int) * (740535996895031503729197056 : Int) = (745874717417007644711953125 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.lo) = N3.frac (745874717417007644711953125) (740535996895031503729197056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (740535996895031503729197056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7766454573207713450093998384211843 : Int) * 740535996895031503729197056 + (745874717417007644711953125 : Int) * 3080629747083331055513459752960000) * (3080629747083331055513459752960000 : Int) = (10869293397662465252095723384211843 : Int) * 3080629747083331055513459752960000 * 740535996895031503729197056 := rfl
  have hBridge57 : ((q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.lo)) = N3.frac (10869293397662465252095723384211843) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((424518175341 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (149640268397 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) - (1 : Rat)) = N3.frac (149640268397) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25950416508979679409541 : Int) * (149640268397 : Int) * (1540314873541665527756729876480000 : Int) = (3883227291417658987462729722575777 : Int) * 5603632866192731045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) - (1 : Rat))) = N3.frac (3883227291417658987462729722575777) (1540314873541665527756729876480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (1559848031315 : Int) * (9626967959635409548479561728 : Int) = (9696371326433531837663671875 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.hi) = N3.frac (9696371326433531837663671875) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1540314873541665527756729876480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3883227291417658987462729722575777 : Int) * 9626967959635409548479561728 + (9696371326433531837663671875 : Int) * 1540314873541665527756729876480000) * (1540314873541665527756729876480000 : Int) = (5434646703647024081488917222575777 : Int) * 1540314873541665527756729876480000 * 9626967959635409548479561728 := rfl
  have hBridge77 : ((q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.hi)) = N3.frac (5434646703647024081488917222575777) (1540314873541665527756729876480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3080629747083331055513459752960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3879373848075 : Int) * 3080629747083331055513459752960000 ≤ (10869293397662465252095723384211843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810838232405206745916884194951168 rfl
  have hInt80 : (10869293397662465252095723384211843 : Int) * 1099511627776 < ((3879373848075 : Int)+1) * 3080629747083331055513459752960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269791514678124309596575558008831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.lo))) = N3.frac (3879373848075) 1099511627776 := root129_rdn_cert (3879373848075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1540314873541665527756729876480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3879373851514 : Int)-1) * 1540314873541665527756729876480000 < (5434646703647024081488917222575777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321586081703657271839113663741951 rfl
  have hInt84 : (5434646703647024081488917222575777 : Int) * 1099511627776 ≤ (3879373851514 : Int) * 1540314873541665527756729876480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218728791838008255917616212738048 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.hi))) = N3.frac (3879373851514) 1099511627776 := root129_rup_cert (3879373851514 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082F02.g.lo = N3.frac (3879373848075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3879373848075 : Int) * 1099511627776 = (3879373848075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.lo))) = q11EdgeS004G014082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082F02.g.hi = N3.frac (1939686925757) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3879373851514 : Int) * 549755813888 = (1939686925757 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F02AtanValue.hi))) = q11EdgeS004G014082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082F02.l.lo = N3.frac (849036350311) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (849036350311 : Int) * 549755813888 = (849036350311 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.lo) = q11EdgeS004G014082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082F02.l.hi = N3.frac (424518175341) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (424518175341 : Int) * 274877906944 = (424518175341 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F02LogValue.hi) = q11EdgeS004G014082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082F02.a.lo = N3.frac (1559848031313) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1559848031313 : Int) * 1099511627776 = (1559848031313 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G014082F02AtanValue.lo = q11EdgeS004G014082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082F02.a.hi = N3.frac (1559848031315) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1559848031315 : Int) * 1099511627776 = (1559848031315 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G014082F02AtanValue.hi = q11EdgeS004G014082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082F02_exact : edge (q11EdgeS004G014082X + frequencyEdge 2) q11EdgeS004G014082Y = q11EdgeS004G014082F02 := by
  rw [q11EdgeS004G014082F02U_exact]
  exact q11EdgeS004G014082F02AtU_exact

end Li2Lean.P0.Q11Data
end
