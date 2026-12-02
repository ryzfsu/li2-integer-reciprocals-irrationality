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
def q11EdgeS004G014082F01U : Rat := ((20346783642786948364541 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082F01LogArgument : Rat := ((429819160174389024751524731005097754626140681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082F01AtanArgument : Rat := ((20346783642786948364541 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082F01U_exact : q11EdgeS004G014082X + frequencyEdge 1 = q11EdgeS004G014082F01U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 2 + (3 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (20346783642786948364541 : Int) * 5603632866192731045000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G014082X + frequencyEdge 1) = N3.frac (20346783642786948364541) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082F01U = N3.frac (20346783642786948364541) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20346783642786948364541 : Int) * 5603632866192731045000 = (20346783642786948364541 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X + frequencyEdge 1) = q11EdgeS004G014082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082F01LogArgument_exact : q11EdgeS004G014082F01U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082F01LogArgument := by
  have hBridge1 : q11EdgeS004G014082F01U = N3.frac (20346783642786948364541) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20346783642786948364541 : Int) * (20346783642786948364541 : Int) * (31400701299075361992158195195706792025000000 : Int) = (413991604606382520386102231005097754626140681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082F01U * q11EdgeS004G014082F01U) = N3.frac (413991604606382520386102231005097754626140681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01U ^ 2) = (q11EdgeS004G014082F01U * q11EdgeS004G014082F01U) := pow_two q11EdgeS004G014082F01U
  have hBridge8 : (q11EdgeS004G014082F01U ^ 2) = N3.frac (413991604606382520386102231005097754626140681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((413991604606382520386102231005097754626140681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (429819160174389024751524731005097754626140681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082F01U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (429819160174389024751524731005097754626140681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082F01LogArgument = N3.frac (429819160174389024751524731005097754626140681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429819160174389024751524731005097754626140681 : Int) * 31400701299075361992158195195706792025000000 = (429819160174389024751524731005097754626140681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082F01U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082F01AtanArgument_exact : q11EdgeS004G014082F01U / q11EdgeS004G014082Y = q11EdgeS004G014082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G014082F01U = N3.frac (20346783642786948364541) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20346783642786948364541 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (20346783642786948364541 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082F01U / q11EdgeS004G014082Y) = N3.frac (20346783642786948364541) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082F01AtanArgument = N3.frac (20346783642786948364541) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20346783642786948364541 : Int) * 3978386050650000000000 = (20346783642786948364541 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082F01U / q11EdgeS004G014082Y) = q11EdgeS004G014082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082F01LogK : Int := 4
def q11EdgeS004G014082F01LogDown : Rat := ((940646117963 : Rat) / 1099511627776)
def q11EdgeS004G014082F01LogUp : Rat := ((235161529491 : Rat) / 274877906944)
def q11EdgeS004G014082F01LogY : Rat := ((-158865509813 : Rat) / 2040157745739)
theorem q11EdgeS004G014082F01LogK_exact : logRed q11EdgeS004G014082F01LogArgument = q11EdgeS004G014082F01LogK := by
  have hBridge1 : q11EdgeS004G014082F01LogArgument = N3.frac (429819160174389024751524731005097754626140681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5942392593515365606966097229741087541750279 : Int) * 429819160174389024751524731005097754626140681 + (81340673561532672511086003174729249694336865 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082F01LogArgument.num = (429819160174389024751524731005097754626140681 : Int) ∧ q11EdgeS004G014082F01LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (-5942392593515365606966097229741087541750279) (81340673561532672511086003174729249694336865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 429819160174389024751524731005097754626140681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (429819160174389024751524731005097754626140681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 429819160174389024751524731005097754626140681 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (429819160174389024751524731005097754626140681 : Int) * 1 * (502411220785205791874531123131308672400000000 : Int) = (429819160174389024751524731005097754626140681 : Int) * 31400701299075361992158195195706792025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082F01LogArgument / pow2z (4 : Int)) = N3.frac (429819160174389024751524731005097754626140681) (502411220785205791874531123131308672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (502411220785205791874531123131308672400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502411220785205791874531123131308672399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (429819160174389024751524731005097754626140681 : Int) * 3 ≤ (4 : Int) * 502411220785205791874531123131308672400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720187402617656093243550299509941425721577957 rfl
  have hBridge42 : (q11EdgeS004G014082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (502411220785205791874531123131308672400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502411220785205791874531123131308672399999999 rfl
  have hInt45 : (2 : Int) * 502411220785205791874531123131308672400000000 ≤ (429819160174389024751524731005097754626140681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284635038952755490505511946752675919078422043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G014082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 429819160174389024751524731005097754626140681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G014082F01LogDown_exact : rdn (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK) = q11EdgeS004G014082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogArgument = N3.frac (429819160174389024751524731005097754626140681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (502411220785205791874531123131308672400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429819160174389024751524731005097754626140681 : Int) * 1 * (502411220785205791874531123131308672400000000 : Int) = (429819160174389024751524731005097754626140681 : Int) * 31400701299075361992158195195706792025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK) = N3.frac (429819160174389024751524731005097754626140681) (502411220785205791874531123131308672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (502411220785205791874531123131308672400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (940646117963 : Int) * 502411220785205791874531123131308672400000000 ≤ (429819160174389024751524731005097754626140681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223841977081181047713346055252165883155456 rfl
  have hInt18 : (429819160174389024751524731005097754626140681 : Int) * 1099511627776 < ((940646117963 : Int)+1) * 502411220785205791874531123131308672400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502187378808124610826817777076056506516844543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK)) = N3.frac (940646117963) 1099511627776 := root129_rdn_cert (940646117963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F01LogDown = N3.frac (940646117963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (940646117963 : Int) * 1099511627776 = (940646117963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK)) = q11EdgeS004G014082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F01LogUp_exact : rup (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK) = q11EdgeS004G014082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G014082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G014082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogArgument = N3.frac (429819160174389024751524731005097754626140681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (502411220785205791874531123131308672400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429819160174389024751524731005097754626140681 : Int) * 1 * (502411220785205791874531123131308672400000000 : Int) = (429819160174389024751524731005097754626140681 : Int) * 31400701299075361992158195195706792025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK) = N3.frac (429819160174389024751524731005097754626140681) (502411220785205791874531123131308672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (502411220785205791874531123131308672400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((940646117964 : Int)-1) * 502411220785205791874531123131308672400000000 < (429819160174389024751524731005097754626140681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223841977081181047713346055252165883155455 rfl
  have hInt18 : (429819160174389024751524731005097754626140681 : Int) * 1099511627776 ≤ (940646117964 : Int) * 502411220785205791874531123131308672400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502187378808124610826817777076056506516844544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK)) = N3.frac (940646117964) 1099511627776 := root129_rup_cert (940646117964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082F01LogUp = N3.frac (235161529491) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (940646117964 : Int) * 274877906944 = (235161529491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082F01LogArgument / pow2z q11EdgeS004G014082F01LogK)) = q11EdgeS004G014082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082F01LogY_exact : logCoordinate q11EdgeS004G014082F01LogDown = q11EdgeS004G014082F01LogY := by
  have hBridge1 : q11EdgeS004G014082F01LogDown = N3.frac (940646117963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((940646117963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-158865509813 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082F01LogDown - (1 : Rat)) = N3.frac (-158865509813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((940646117963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2040157745739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082F01LogDown + (1 : Rat)) = N3.frac (2040157745739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-158865509813 : Int) * 1099511627776 * (2040157745739 : Int) = (-158865509813 : Int) * 1099511627776 * (2040157745739 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082F01LogDown - (1 : Rat)) / (q11EdgeS004G014082F01LogDown + (1 : Rat))) = N3.frac (-158865509813) (2040157745739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082F01LogDown = ((q11EdgeS004G014082F01LogDown - (1 : Rat)) / (q11EdgeS004G014082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082F01LogDown = N3.frac (-158865509813) (2040157745739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt23 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-158865509813 : Int) * 2040157745739 = (-158865509813 : Int) * 2040157745739 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082F01LogDown = q11EdgeS004G014082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082F01LogH0 : Rat := ((481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332 : Rat) / 480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385)
def q11EdgeS004G014082F01LogH1 : Rat := ((38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163 : Rat) / 115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185)
def q11EdgeS004G014082F01LogH2 : Rat := ((5576465604305215279545573249523525015230469361424401514605915748293632607072 : Rat) / 27761518705710378183116483807916879198879858242464101455225334021252614930985)
def q11EdgeS004G014082F01LogH3 : Rat := ((191470192773844475217240699420868889928931980893575 : Rat) / 1333968945128410909728669498630208662839773145031357)
def q11EdgeS004G014082F01LogH4 : Rat := ((5112424906040057721430228 : Rat) / 45784679902487219899217331)
def q11EdgeS004G014082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F01LogP1 : Rat := ((25238250208144399294969 : Rat) / 4162243627498838172656121)
def q11EdgeS004G014082F01LogP2 : Rat := ((636969273568900814336593686363491544268710961 : Rat) / 17324272014654687139333370112080631984932118766641)
def q11EdgeS004G014082F01LogP3 : Rat := ((16075989901231897793782170350909371326513940507803724803454842455209 : Rat) / 72107840794052930345757100799784101815272359071335328455130737717539259561)
def q11EdgeS004G014082F01LogP4 : Rat := ((405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521 : Rat) / 300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881)
def q11EdgeS004G014082F01LogP5 : Rat := ((10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849 : Rat) / 1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601)
def q11EdgeS004G014082F01LogP6 : Rat := ((258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681 : Rat) / 5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721)
theorem q11EdgeS004G014082F01LogH6_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 6 0 = q11EdgeS004G014082F01LogH6 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082F01LogH5_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 5 1 = q11EdgeS004G014082F01LogH5 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25238250208144399294969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4162243627498838172656121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH6)) = q11EdgeS004G014082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 5 0 q11EdgeS004G014082F01LogH6 q11EdgeS004G014082F01LogH5 q11EdgeS004G014082F01LogH6_exact hBridge32
theorem q11EdgeS004G014082F01LogH4_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 4 2 = q11EdgeS004G014082F01LogH4 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH4 = N3.frac (5112424906040057721430228) (45784679902487219899217331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45784679902487219899217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25238250208144399294969 : Int) * (1 : Int) * (45784679902487219899217331 : Int) = (25238250208144399294969 : Int) * 4162243627498838172656121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH5) = N3.frac (25238250208144399294969) (45784679902487219899217331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45784679902487219899217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45784679902487219899217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45784679902487219899217331 + (25238250208144399294969 : Int) * 9) * (45784679902487219899217331 : Int) = (5112424906040057721430228 : Int) * 9 * 45784679902487219899217331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH5)) = N3.frac (5112424906040057721430228) (45784679902487219899217331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45784679902487219899217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45784679902487219899217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5112424906040057721430228 : Int) * 45784679902487219899217331 = (5112424906040057721430228 : Int) * 45784679902487219899217331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH5)) = q11EdgeS004G014082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 4 1 q11EdgeS004G014082F01LogH5 q11EdgeS004G014082F01LogH4 q11EdgeS004G014082F01LogH5_exact hBridge32
theorem q11EdgeS004G014082F01LogH3_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 3 3 = q11EdgeS004G014082F01LogH3 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH3 = N3.frac (191470192773844475217240699420868889928931980893575) (1333968945128410909728669498630208662839773145031357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F01LogH4 = N3.frac (5112424906040057721430228) (45784679902487219899217331) := rfl
  have hInt19 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45784679902487219899217331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190566992161201558532667071232886951834253306433051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25238250208144399294969 : Int) * (5112424906040057721430228 : Int) * (190566992161201558532667071232886951834253306433051 : Int) = (129028658948988097796232598283134013525524922932 : Int) * 4162243627498838172656121 * 45784679902487219899217331 := rfl
  have hBridge23 : ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH4) = N3.frac (129028658948988097796232598283134013525524922932) (190566992161201558532667071232886951834253306433051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190566992161201558532667071232886951834253306433051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1333968945128410909728669498630208662839773145031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 190566992161201558532667071232886951834253306433051 + (129028658948988097796232598283134013525524922932 : Int) * 7) * (1333968945128410909728669498630208662839773145031357 : Int) = (191470192773844475217240699420868889928931980893575 : Int) * 7 * 190566992161201558532667071232886951834253306433051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH4)) = N3.frac (191470192773844475217240699420868889928931980893575) (1333968945128410909728669498630208662839773145031357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1333968945128410909728669498630208662839773145031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1333968945128410909728669498630208662839773145031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191470192773844475217240699420868889928931980893575 : Int) * 1333968945128410909728669498630208662839773145031357 = (191470192773844475217240699420868889928931980893575 : Int) * 1333968945128410909728669498630208662839773145031357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH4)) = q11EdgeS004G014082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 3 2 q11EdgeS004G014082F01LogH4 q11EdgeS004G014082F01LogH3 q11EdgeS004G014082F01LogH4_exact hBridge32
theorem q11EdgeS004G014082F01LogH2_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 2 4 = q11EdgeS004G014082F01LogH2 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH2 = N3.frac (5576465604305215279545573249523525015230469361424401514605915748293632607072) (27761518705710378183116483807916879198879858242464101455225334021252614930985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F01LogH3 = N3.frac (191470192773844475217240699420868889928931980893575) (1333968945128410909728669498630208662839773145031357) := rfl
  have hInt19 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1333968945128410909728669498630208662839773145031357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5552303741142075636623296761583375839775971648492820291045066804250522986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25238250208144399294969 : Int) * (191470192773844475217240699420868889928931980893575 : Int) * (5552303741142075636623296761583375839775971648492820291045066804250522986197 : Int) = (4832372632627928584455297588029835090899542586316244712169788808621924175 : Int) * 4162243627498838172656121 * 1333968945128410909728669498630208662839773145031357 := rfl
  have hBridge23 : ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH3) = N3.frac (4832372632627928584455297588029835090899542586316244712169788808621924175) (5552303741142075636623296761583375839775971648492820291045066804250522986197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5552303741142075636623296761583375839775971648492820291045066804250522986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27761518705710378183116483807916879198879858242464101455225334021252614930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5552303741142075636623296761583375839775971648492820291045066804250522986197 + (4832372632627928584455297588029835090899542586316244712169788808621924175 : Int) * 5) * (27761518705710378183116483807916879198879858242464101455225334021252614930985 : Int) = (5576465604305215279545573249523525015230469361424401514605915748293632607072 : Int) * 5 * 5552303741142075636623296761583375839775971648492820291045066804250522986197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH3)) = N3.frac (5576465604305215279545573249523525015230469361424401514605915748293632607072) (27761518705710378183116483807916879198879858242464101455225334021252614930985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27761518705710378183116483807916879198879858242464101455225334021252614930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27761518705710378183116483807916879198879858242464101455225334021252614930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5576465604305215279545573249523525015230469361424401514605915748293632607072 : Int) * 27761518705710378183116483807916879198879858242464101455225334021252614930985 = (5576465604305215279545573249523525015230469361424401514605915748293632607072 : Int) * 27761518705710378183116483807916879198879858242464101455225334021252614930985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH3)) = q11EdgeS004G014082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 2 3 q11EdgeS004G014082F01LogH3 q11EdgeS004G014082F01LogH2 q11EdgeS004G014082F01LogH3_exact hBridge32
theorem q11EdgeS004G014082F01LogH1_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 1 5 = q11EdgeS004G014082F01LogH1 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH1 = N3.frac (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163) (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F01LogH2 = N3.frac (5576465604305215279545573249523525015230469361424401514605915748293632607072) (27761518705710378183116483807916879198879858242464101455225334021252614930985) := rfl
  have hInt19 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27761518705710378183116483807916879198879858242464101455225334021252614930985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25238250208144399294969 : Int) * (5576465604305215279545573249523525015230469361424401514605915748293632607072 : Int) * (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) = (140740234198566182926156393827722488140469739856285943465114907396704118780440700884229106203420768 : Int) * 4162243627498838172656121 * 27761518705710378183116483807916879198879858242464101455225334021252614930985 := rfl
  have hBridge23 : ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH2) = N3.frac (140740234198566182926156393827722488140469739856285943465114907396704118780440700884229106203420768) (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 + (140740234198566182926156393827722488140469739856285943465114907396704118780440700884229106203420768 : Int) * 3) * (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) = (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163 : Int) * 3 * 115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH2)) = N3.frac (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163) (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163 : Int) * 115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 = (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163 : Int) * 115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH2)) = q11EdgeS004G014082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 1 4 q11EdgeS004G014082F01LogH2 q11EdgeS004G014082F01LogH1 q11EdgeS004G014082F01LogH2_exact hBridge32
theorem q11EdgeS004G014082F01LogH0_exact : hsum (q11EdgeS004G014082F01LogY ^ 2) 0 6 = q11EdgeS004G014082F01LogH0 := by
  have hBridge1 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt2 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge6 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge8 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082F01LogH0 = N3.frac (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332) (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082F01LogH1 = N3.frac (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163) (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185) := rfl
  have hInt19 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25238250208144399294969 : Int) * (38657475008376171303510059779545932381793796782658922839608864572182008530691216050332812613054357163 : Int) * (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) = (975647026676486819279547653866983984427526703265934061336767985910752899325521041707863201596553468143522879684010715012947 : Int) * 4162243627498838172656121 * 115550204322532815361751710157154629680959981128407910688431248994355913235732326048345750520552809185 := rfl
  have hBridge23 : ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH1) = N3.frac (975647026676486819279547653866983984427526703265934061336767985910752899325521041707863201596553468143522879684010715012947) (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 + (975647026676486819279547653866983984427526703265934061336767985910752899325521041707863201596553468143522879684010715012947 : Int) * 1) * (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) = (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332 : Int) * 1 * 480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH1)) = N3.frac (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332) (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332 : Int) * 480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 = (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332 : Int) * 480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082F01LogY ^ 2) * q11EdgeS004G014082F01LogH1)) = q11EdgeS004G014082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 0 5 q11EdgeS004G014082F01LogH1 q11EdgeS004G014082F01LogH0 q11EdgeS004G014082F01LogH1_exact hBridge32
theorem q11EdgeS004G014082F01LogP0_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F01LogP0 := by
  have hBridge1 : q11EdgeS004G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082F01LogP1_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F01LogP1 := by
  have hBridge1 : q11EdgeS004G014082F01LogP1 = N3.frac (25238250208144399294969) (4162243627498838172656121) := rfl
  have hBridge2 : q11EdgeS004G014082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt4 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge8 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge10 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25238250208144399294969 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 1 * 4162243627498838172656121 := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogP0 * (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25238250208144399294969 : Int) * 4162243627498838172656121 = (25238250208144399294969 : Int) * 4162243627498838172656121 := rfl
  have hBridge19 : (q11EdgeS004G014082F01LogP0 * (q11EdgeS004G014082F01LogY ^ 2)) = q11EdgeS004G014082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 0 q11EdgeS004G014082F01LogP0 q11EdgeS004G014082F01LogP1 q11EdgeS004G014082F01LogP0_exact hBridge19
theorem q11EdgeS004G014082F01LogP2_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F01LogP2 := by
  have hBridge1 : q11EdgeS004G014082F01LogP2 = N3.frac (636969273568900814336593686363491544268710961) (17324272014654687139333370112080631984932118766641) := rfl
  have hBridge2 : q11EdgeS004G014082F01LogP1 = N3.frac (25238250208144399294969) (4162243627498838172656121) := rfl
  have hBridge3 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt4 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge8 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge10 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge9.trans hBridge8
  have hInt11 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17324272014654687139333370112080631984932118766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25238250208144399294969 : Int) * (25238250208144399294969 : Int) * (17324272014654687139333370112080631984932118766641 : Int) = (636969273568900814336593686363491544268710961 : Int) * 4162243627498838172656121 * 4162243627498838172656121 := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogP1 * (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (636969273568900814336593686363491544268710961) (17324272014654687139333370112080631984932118766641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17324272014654687139333370112080631984932118766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17324272014654687139333370112080631984932118766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (636969273568900814336593686363491544268710961 : Int) * 17324272014654687139333370112080631984932118766641 = (636969273568900814336593686363491544268710961 : Int) * 17324272014654687139333370112080631984932118766641 := rfl
  have hBridge19 : (q11EdgeS004G014082F01LogP1 * (q11EdgeS004G014082F01LogY ^ 2)) = q11EdgeS004G014082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 1 q11EdgeS004G014082F01LogP1 q11EdgeS004G014082F01LogP2 q11EdgeS004G014082F01LogP1_exact hBridge19
theorem q11EdgeS004G014082F01LogP3_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F01LogP3 := by
  have hBridge1 : q11EdgeS004G014082F01LogP3 = N3.frac (16075989901231897793782170350909371326513940507803724803454842455209) (72107840794052930345757100799784101815272359071335328455130737717539259561) := rfl
  have hBridge2 : q11EdgeS004G014082F01LogP2 = N3.frac (636969273568900814336593686363491544268710961) (17324272014654687139333370112080631984932118766641) := rfl
  have hBridge3 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt4 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge8 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge10 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge9.trans hBridge8
  have hInt11 : (17324272014654687139333370112080631984932118766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72107840794052930345757100799784101815272359071335328455130737717539259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (636969273568900814336593686363491544268710961 : Int) * (25238250208144399294969 : Int) * (72107840794052930345757100799784101815272359071335328455130737717539259561 : Int) = (16075989901231897793782170350909371326513940507803724803454842455209 : Int) * 17324272014654687139333370112080631984932118766641 * 4162243627498838172656121 := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogP2 * (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (16075989901231897793782170350909371326513940507803724803454842455209) (72107840794052930345757100799784101815272359071335328455130737717539259561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72107840794052930345757100799784101815272359071335328455130737717539259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72107840794052930345757100799784101815272359071335328455130737717539259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16075989901231897793782170350909371326513940507803724803454842455209 : Int) * 72107840794052930345757100799784101815272359071335328455130737717539259561 = (16075989901231897793782170350909371326513940507803724803454842455209 : Int) * 72107840794052930345757100799784101815272359071335328455130737717539259561 := rfl
  have hBridge19 : (q11EdgeS004G014082F01LogP2 * (q11EdgeS004G014082F01LogY ^ 2)) = q11EdgeS004G014082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 2 q11EdgeS004G014082F01LogP2 q11EdgeS004G014082F01LogP3 q11EdgeS004G014082F01LogP2_exact hBridge19
theorem q11EdgeS004G014082F01LogP4_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F01LogP4 := by
  have hBridge1 : q11EdgeS004G014082F01LogP4 = N3.frac (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521) (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881) := rfl
  have hBridge2 : q11EdgeS004G014082F01LogP3 = N3.frac (16075989901231897793782170350909371326513940507803724803454842455209) (72107840794052930345757100799784101815272359071335328455130737717539259561) := rfl
  have hBridge3 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt4 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge8 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge10 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge9.trans hBridge8
  have hInt11 : (72107840794052930345757100799784101815272359071335328455130737717539259561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16075989901231897793782170350909371326513940507803724803454842455209 : Int) * (25238250208144399294969 : Int) * (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 : Int) = (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521 : Int) * 72107840794052930345757100799784101815272359071335328455130737717539259561 * 4162243627498838172656121 := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogP3 * (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521) (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521 : Int) * 300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 = (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521 : Int) * 300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 := rfl
  have hBridge19 : (q11EdgeS004G014082F01LogP3 * (q11EdgeS004G014082F01LogY ^ 2)) = q11EdgeS004G014082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 3 q11EdgeS004G014082F01LogP3 q11EdgeS004G014082F01LogP4 q11EdgeS004G014082F01LogP3_exact hBridge19
theorem q11EdgeS004G014082F01LogP5_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F01LogP5 := by
  have hBridge1 : q11EdgeS004G014082F01LogP5 = N3.frac (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849) (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601) := rfl
  have hBridge2 : q11EdgeS004G014082F01LogP4 = N3.frac (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521) (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881) := rfl
  have hBridge3 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt4 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge8 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge10 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge9.trans hBridge8
  have hInt11 : (300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405729855470893205557824251951525885821173663483540620449845804418036752279433148561543521 : Int) * (25238250208144399294969 : Int) * (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 : Int) = (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849 : Int) * 300130400837747572368186260148453583586909041891968599190730516868456917495408639086612339014422881 * 4162243627498838172656121 := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogP4 * (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849) (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849 : Int) * 1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 = (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849 : Int) * 1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 := rfl
  have hBridge19 : (q11EdgeS004G014082F01LogP4 * (q11EdgeS004G014082F01LogY ^ 2)) = q11EdgeS004G014082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 4 q11EdgeS004G014082F01LogP4 q11EdgeS004G014082F01LogP5 q11EdgeS004G014082F01LogP4_exact hBridge19
theorem q11EdgeS004G014082F01LogP6_exact : (q11EdgeS004G014082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F01LogP6 := by
  have hBridge1 : q11EdgeS004G014082F01LogP6 = N3.frac (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681) (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721) := rfl
  have hBridge2 : q11EdgeS004G014082F01LogP5 = N3.frac (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849) (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601) := rfl
  have hBridge3 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hInt4 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge8 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge10 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge9.trans hBridge8
  have hInt11 : (1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10239911609288667488193415929226284808087030623493921739263904053050273939950775308181751320010557088938809845849 : Int) * (25238250208144399294969 : Int) * (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 : Int) = (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681 : Int) * 1249215848305586794836655685177512522087681731701728747770022836287055821818226920441408594161323558077975553079495687104601 * 4162243627498838172656121 := rfl
  have hBridge15 : (q11EdgeS004G014082F01LogP5 * (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681) (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681 : Int) * 5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 = (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681 : Int) * 5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 := rfl
  have hBridge19 : (q11EdgeS004G014082F01LogP5 * (q11EdgeS004G014082F01LogY ^ 2)) = q11EdgeS004G014082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01LogY ^ 2) 5 q11EdgeS004G014082F01LogP5 q11EdgeS004G014082F01LogP6 q11EdgeS004G014082F01LogP5_exact hBridge19
def q11EdgeS004G014082F01LogPositive : QI := ⟨((2876909926317 : Rat) / 1099511627776), ((179806870395 : Rat) / 68719476736)⟩
theorem q11EdgeS004G014082F01LogPositive_exact : logPos q11EdgeS004G014082F01LogArgument q11EdgeS004G014082F01LogK = q11EdgeS004G014082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082F01LogArgument q11EdgeS004G014082F01LogK q11EdgeS004G014082F01LogDown q11EdgeS004G014082F01LogUp q11EdgeS004G014082F01LogY q11EdgeS004G014082F01LogH0 q11EdgeS004G014082F01LogP6 q11EdgeS004G014082F01LogPositive
    q11EdgeS004G014082F01LogDown_exact q11EdgeS004G014082F01LogUp_exact q11EdgeS004G014082F01LogY_exact q11EdgeS004G014082F01LogH0_exact q11EdgeS004G014082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F01LogDown = N3.frac (940646117963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082F01LogUp = N3.frac (235161529491) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G014082F01LogY = N3.frac (-158865509813) (2040157745739) := rfl
  have hBridge7 : q11EdgeS004G014082F01LogH0 = N3.frac (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332) (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385) := rfl
  have hBridge8 : q11EdgeS004G014082F01LogP6 = N3.frac (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681) (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (940646117963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940646117962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2040157745739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2040157745738 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-158865509813 : Int) * 1 < (0 : Int) * 2040157745739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158865509812 rfl
  have hBridge16 : q11EdgeS004G014082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082F01LogY) = N3.frac (158865509813) (2040157745739) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-158865509813) (2040157745739))
  have hInt18 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-158865509813 : Int) * (481923748624327402831391986447209304988184993408431501952795559956427244299342885411650171953706123328164110815289850250284332 : Int) * (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) = (-76561062016195830265035307607378692848065412919386515090420171693040622231657805471816244937034637517308643766000849135375846051386149916 : Int) * 2040157745739 * 480948101597650916012112438793342321003757466705165567891458791970516491400017364369942308752109569860020587935605839535271385 := rfl
  have hBridge22 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0) = N3.frac (-76561062016195830265035307607378692848065412919386515090420171693040622231657805471816244937034637517308643766000849135375846051386149916) (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76561062016195830265035307607378692848065412919386515090420171693040622231657805471816244937034637517308643766000849135375846051386149916 : Int) * (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) = (-153122124032391660530070615214757385696130825838773030180840343386081244463315610943632489874069275034617287532001698270751692102772299832 : Int) * 1 * 981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) = N3.frac (-153122124032391660530070615214757385696130825838773030180840343386081244463315610943632489874069275034617287532001698270751692102772299832) (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10607883241510997211785258640554676319650558699065571730060422058897743931056353655204338767889007278892498030086463243245674656712753992224983045536190179645819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158865509813 : Int) * (258437451304509962982866478896922397228457790243448802714338183020394689289710555562320555151127095600027001636550661356714551171233681 : Int) * (10607883241510997211785258640554676319650558699065571730060422058897743931056353655204338767889007278892498030086463243245674656712753992224983045536190179645819 : Int) = (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * 2040157745739 * 5199540703980483936326051597353186132774529229819527817553044655243579672723467898832350334092376950978480079888806080633655591727041925348129912721 := rfl
  have hBridge32 : ((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) = N3.frac (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653) (10607883241510997211785258640554676319650558699065571730060422058897743931056353655204338767889007278892498030086463243245674656712753992224983045536190179645819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2040157745739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-158865509813 : Int) * (-158865509813 : Int) * (4162243627498838172656121 : Int) = (25238250208144399294969 : Int) * 2040157745739 * 2040157745739 := rfl
  have hBridge37 : (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) = N3.frac (25238250208144399294969) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082F01LogY ^ 2) = (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogY) := pow_two q11EdgeS004G014082F01LogY
  have hBridge39 : (q11EdgeS004G014082F01LogY ^ 2) = N3.frac (25238250208144399294969) (4162243627498838172656121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4162243627498838172656121 - (25238250208144399294969 : Int) * 1) * (4162243627498838172656121 : Int) = (4137005377290693773361152 : Int) * 1 * 4162243627498838172656121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2)) = N3.frac (4137005377290693773361152) (4162243627498838172656121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10607883241510997211785258640554676319650558699065571730060422058897743931056353655204338767889007278892498030086463243245674656712753992224983045536190179645819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4162243627498838172656121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10543561102927072827677294032926126082783347154474550943118438621161623214866458754242374375527603768241049856335273236770208828153357575709912659250635109040128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4137005377290693773361152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * 4162243627498838172656121 * (10543561102927072827677294032926126082783347154474550943118438621161623214866458754242374375527603768241049856335273236770208828153357575709912659250635109040128 : Int) = (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * 10607883241510997211785258640554676319650558699065571730060422058897743931056353655204338767889007278892498030086463243245674656712753992224983045536190179645819 * (4137005377290693773361152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))) = N3.frac (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653) (10543561102927072827677294032926126082783347154474550943118438621161623214866458754242374375527603768241049856335273236770208828153357575709912659250635109040128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10543561102927072827677294032926126082783347154474550943118438621161623214866458754242374375527603768241049856335273236770208828153357575709912659250635109040128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * (5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 : Int) = (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * 1 * 10543561102927072827677294032926126082783347154474550943118438621161623214866458754242374375527603768241049856335273236770208828153357575709912659250635109040128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2)))) = N3.frac (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653) (5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G014082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G014082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((235161529491 : Int) * 1099511627776 - (940646117963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G014082F01LogUp - q11EdgeS004G014082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (940646117963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (940646117963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (940646117963 : Int) = (1 : Int) * 1099511627776 * (940646117963 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082F01LogUp - q11EdgeS004G014082F01LogDown) / q11EdgeS004G014082F01LogDown) = N3.frac (1) (940646117963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2029635512313461519327879101338279270935794327236351056550299434573612468861793310191657067289063725386402097344540098078265199419521333324158186905747258490224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-153122124032391660530070615214757385696130825838773030180840343386081244463315610943632489874069275034617287532001698270751692102772299832 : Int) * 5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 - (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * 981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515) * (2029635512313461519327879101338279270935794327236351056550299434573612468861793310191657067289063725386402097344540098078265199419521333324158186905747258490224640 : Int) = (-316733525252104241768476197727271050400081919668326833644519151517889434665042697461455959303503187983934570532498840197437792516621877793041623087447889202949637 : Int) * 981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 * 5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) = N3.frac (-316733525252104241768476197727271050400081919668326833644519151517889434665042697461455959303503187983934570532498840197437792516621877793041623087447889202949637) (2029635512313461519327879101338279270935794327236351056550299434573612468861793310191657067289063725386402097344540098078265199419521333324158186905747258490224640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2029635512313461519327879101338279270935794327236351056550299434573612468861793310191657067289063725386402097344540098078265199419521333324158186905747258490224640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (193561125975938941891467962392642905324534828876147370963125174958573576818637209910550791481882450617447099432424554641558189336731084186950510683607793664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-316733525252104241768476197727271050400081919668326833644519151517889434665042697461455959303503187983934570532498840197437792516621877793041623087447889202949637 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2029635512313461519327879101338279270935794327236351056550299434573612468861793310191657067289063725386402097344540098078265199419521333324158186905747258490224640) * (193561125975938941891467962392642905324534828876147370963125174958573576818637209910550791481882450617447099432424554641558189336731084186950510683607793664000000000000000000000 : Int) = (506459332127147656503527972784468433141636659323613262036042303543439448568134593840452003012610261997613891059512476963989163747642941996294765142058492600435342408532530332427 : Int) * 2029635512313461519327879101338279270935794327236351056550299434573612468861793310191657067289063725386402097344540098078265199419521333324158186905747258490224640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogK : Rat) * L2.lo)) = N3.frac (506459332127147656503527972784468433141636659323613262036042303543439448568134593840452003012610261997613891059512476963989163747642941996294765142058492600435342408532530332427) (193561125975938941891467962392642905324534828876147370963125174958573576818637209910550791481882450617447099432424554641558189336731084186950510683607793664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-153122124032391660530070615214757385696130825838773030180840343386081244463315610943632489874069275034617287532001698270751692102772299832 : Int) * 5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 + (41056797456263337175410841354067782512397045078776911426577793650427102490487598264615517887412989304056278751556406151236775422533514992221611653 : Int) * 981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515) * (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 : Int) = (-105577841750690876011478291652548661350746429158597429306602831098696989921310622864179427950946478011720420843578238954266364694628475158655424093634626187325609 : Int) * 981209994772915037189119732748026882900371945021899932736200328458781078846183006198437678673184990206348540462835029279523832201192378515 * 5271780551463536413838647016463063041391673577237275471559219310580811607433229377121187187763801884120524928167636618385104414076678787854956329625317554520064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) = N3.frac (-105577841750690876011478291652548661350746429158597429306602831098696989921310622864179427950946478011720420843578238954266364694628475158655424093634626187325609) (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (940646117963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-105577841750690876011478291652548661350746429158597429306602831098696989921310622864179427950946478011720420843578238954266364694628475158655424093634626187325609 : Int) * 940646117963 + (1 : Int) * 676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880) * (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 : Int) = (-105577841749971641479116392809871090275472865737484099108398249515356346899480662703297430566233389138556391197908803686364035665645220579155611748815191000903849 : Int) * 676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 * 940646117963 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogUp - q11EdgeS004G014082F01LogDown) / q11EdgeS004G014082F01LogDown)) = N3.frac (-105577841749971641479116392809871090275472865737484099108398249515356346899480662703297430566233389138556391197908803686364035665645220579155611748815191000903849) (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (64520375325312980630489320797547635108178276292049123654375058319524525606212403303516930493960816872482366477474851547186063112243694728983503561202597888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-105577841749971641479116392809871090275472865737484099108398249515356346899480662703297430566233389138556391197908803686364035665645220579155611748815191000903849 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880) * (64520375325312980630489320797547635108178276292049123654375058319524525606212403303516930493960816872482366477474851547186063112243694728983503561202597888000000000000000000000 : Int) = (168819777375785482025072702956243494133956364178034421664241743885180836690604047959592059853546090909739553436410339180304537060023906450747033601591480919630547166230425971111 : Int) * 676545170771153839775959700446093090311931442412117018850099811524537489620597770063885689096354575128800699114846699359421733139840444441386062301915752830074880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogUp - q11EdgeS004G014082F01LogDown) / q11EdgeS004G014082F01LogDown)) + ((q11EdgeS004G014082F01LogK : Rat) * L2.hi)) = N3.frac (168819777375785482025072702956243494133956364178034421664241743885180836690604047959592059853546090909739553436410339180304537060023906450747033601591480919630547166230425971111) (64520375325312980630489320797547635108178276292049123654375058319524525606212403303516930493960816872482366477474851547186063112243694728983503561202597888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (193561125975938941891467962392642905324534828876147370963125174958573576818637209910550791481882450617447099432424554641558189336731084186950510683607793664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2876909926317 : Int) * 193561125975938941891467962392642905324534828876147370963125174958573576818637209910550791481882450617447099432424554641558189336731084186950510683607793664000000000000000000000 ≤ (506459332127147656503527972784468433141636659323613262036042303543439448568134593840452003012610261997613891059512476963989163747642941996294765142058492600435342408532530332427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191876370223713745015886354348847339283447978792384735726158408112784881254865384966292777383156804011798821150717135792941127660290638348738108884335042357526817254905166692352 rfl
  have hInt115 : (506459332127147656503527972784468433141636659323613262036042303543439448568134593840452003012610261997613891059512476963989163747642941996294765142058492600435342408532530332427 : Int) * 1099511627776 < ((2876909926317 : Int)+1) * 193561125975938941891467962392642905324534828876147370963125174958573576818637209910550791481882450617447099432424554641558189336731084186950510683607793664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684755752225196875581608043795566041086850083762635236966766845788695563771824944258014098725646605648278281707418848617061676440445838212401799272751306473182745094833307647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogK : Rat) * L2.lo))) = N3.frac (2876909926317) 1099511627776 := root129_rdn_cert (2876909926317 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (64520375325312980630489320797547635108178276292049123654375058319524525606212403303516930493960816872482366477474851547186063112243694728983503561202597888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2876909926320 : Int)-1) * 64520375325312980630489320797547635108178276292049123654375058319524525606212403303516930493960816872482366477474851547186063112243694728983503561202597888000000000000000000000 < (168819777375785482025072702956243494133956364178034421664241743885180836690604047959592059853546090909739553436410339180304537060023906450747033601591480919630547166230425971111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11440226701170411574290302474406930669814370172529699949445272925727660161032501547424638923116129739935800622391122236311169602957782463377053119963333003559717394121161179135 rfl
  have hInt119 : (168819777375785482025072702956243494133956364178034421664241743885180836690604047959592059853546090909739553436410339180304537060023906450747033601591480919630547166230425971111 : Int) * 1099511627776 ≤ (2876909926320 : Int) * 64520375325312980630489320797547635108178276292049123654375058319524525606212403303516930493960816872482366477474851547186063112243694728983503561202597888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53080148624142569056199018323140704438363906119519423704929785393796865445179901756092291570844687132546565855083729310874893509285912265606450441239264884440282605878838820864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogUp - q11EdgeS004G014082F01LogDown) / q11EdgeS004G014082F01LogDown)) + ((q11EdgeS004G014082F01LogK : Rat) * L2.hi))) = N3.frac (2876909926320) 1099511627776 := root129_rup_cert (2876909926320 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082F01LogPositive.lo = N3.frac (2876909926317) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G014082F01LogPositive.hi = N3.frac (179806870395) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2876909926317 : Int) * 1099511627776 = (2876909926317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogK : Rat) * L2.lo))) = q11EdgeS004G014082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2876909926320 : Int) * 68719476736 = (179806870395 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082F01LogY * q11EdgeS004G014082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082F01LogY) * q11EdgeS004G014082F01LogP6) / ((1 : Rat) - (q11EdgeS004G014082F01LogY ^ 2))))) + ((q11EdgeS004G014082F01LogUp - q11EdgeS004G014082F01LogDown) / q11EdgeS004G014082F01LogDown)) + ((q11EdgeS004G014082F01LogK : Rat) * L2.hi))) = q11EdgeS004G014082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082F01LogValue : QI := ⟨((2876909926317 : Rat) / 1099511627776), ((179806870395 : Rat) / 68719476736)⟩
theorem q11EdgeS004G014082F01LogValue_exact : logI q11EdgeS004G014082F01LogArgument = q11EdgeS004G014082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082F01LogArgument q11EdgeS004G014082F01LogK q11EdgeS004G014082F01LogPositive q11EdgeS004G014082F01LogValue q11EdgeS004G014082F01LogK_exact q11EdgeS004G014082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F01LogArgument = N3.frac (429819160174389024751524731005097754626140681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (429819160174389024751524731005097754626140681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429819160174389024751524731005097754626140680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F01LogPositive.lo = N3.frac (2876909926317) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082F01LogPositive.hi = N3.frac (179806870395) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G014082F01LogValue.lo = N3.frac (2876909926317) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082F01LogValue.hi = N3.frac (179806870395) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2876909926317 : Int) * 1099511627776 = (2876909926317 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082F01LogPositive.lo = q11EdgeS004G014082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179806870395 : Int) * 68719476736 = (179806870395 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G014082F01LogPositive.hi = q11EdgeS004G014082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082F01AtanMagnitude : Rat := ((20346783642786948364541 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082F01AtanReduced : Rat := ((3978386050650000000000 : Rat) / 20346783642786948364541)
def q11EdgeS004G014082F01AtanRatio : Rat := ((-4433239440186948364541 : Rat) / 85365520621797793458164)
def q11EdgeS004G014082F01AtanDown : Rat := ((-57100317291 : Rat) / 1099511627776)
def q11EdgeS004G014082F01AtanUp : Rat := ((-28550158645 : Rat) / 549755813888)
def q11EdgeS004G014082F01AtanIndex : Nat := 1
theorem q11EdgeS004G014082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082F01AtanArgument = q11EdgeS004G014082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082F01AtanArgument = N3.frac (20346783642786948364541) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (20346783642786948364541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20346783642786948364541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082F01AtanMagnitude = N3.frac (20346783642786948364541) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20346783642786948364541 : Int) * 3978386050650000000000 = (20346783642786948364541 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082F01AtanArgument = q11EdgeS004G014082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082F01AtanMagnitude = q11EdgeS004G014082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G014082F01AtanMagnitude = N3.frac (20346783642786948364541) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (20346783642786948364541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16368397592136948364540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (20346783642786948364541 : Int) = (3978386050650000000000 : Int) * 1 * (20346783642786948364541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082F01AtanMagnitude) = N3.frac (3978386050650000000000) (20346783642786948364541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082F01AtanReduced = N3.frac (3978386050650000000000) (20346783642786948364541) := rfl
  have hInt14 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 20346783642786948364541 = (3978386050650000000000 : Int) * 20346783642786948364541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082F01AtanMagnitude) = q11EdgeS004G014082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082F01AtanIndex_exact : atIdx q11EdgeS004G014082F01AtanReduced = q11EdgeS004G014082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G014082F01AtanReduced = N3.frac (3978386050650000000000) (20346783642786948364541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20346783642786948364541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20346783642786948364540 rfl
  have hInt12 : (1 : Int) * 20346783642786948364541 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11480304762413051635459 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20346783642786948364541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20346783642786948364540 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3978386050650000000000 : Int) * 8 < (3 : Int) * 20346783642786948364541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29213262523160845093622 rfl
  have hBridge25 : q11EdgeS004G014082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G014082F01AtanIndex]
theorem q11EdgeS004G014082F01AtanRatio_exact : (q11EdgeS004G014082F01AtanReduced - (q11EdgeS004G014082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082F01AtanReduced * ((q11EdgeS004G014082F01AtanIndex : Rat) / 4)) = q11EdgeS004G014082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G014082F01AtanReduced = N3.frac (3978386050650000000000) (20346783642786948364541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G014082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G014082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81387134571147793458164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 4 - (1 : Int) * 20346783642786948364541) * (81387134571147793458164 : Int) = (-4433239440186948364541 : Int) * 20346783642786948364541 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082F01AtanReduced - ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4433239440186948364541) (81387134571147793458164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (1 : Int) * (20346783642786948364541 : Int) = (994596512662500000000 : Int) * 20346783642786948364541 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082F01AtanReduced * ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (994596512662500000000) (20346783642786948364541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20346783642786948364541 + (994596512662500000000 : Int) * 1) * (20346783642786948364541 : Int) = (21341380155449448364541 : Int) * 1 * 20346783642786948364541 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082F01AtanReduced * ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21341380155449448364541) (20346783642786948364541) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81387134571147793458164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20346783642786948364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85365520621797793458164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21341380155449448364541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4433239440186948364541 : Int) * 20346783642786948364541 * (85365520621797793458164 : Int) = (-4433239440186948364541 : Int) * 81387134571147793458164 * (21341380155449448364541 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082F01AtanReduced - ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F01AtanReduced * ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4433239440186948364541) (85365520621797793458164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082F01AtanRatio = N3.frac (-4433239440186948364541) (85365520621797793458164) := rfl
  have hInt35 : (85365520621797793458164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (85365520621797793458164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4433239440186948364541 : Int) * 85365520621797793458164 = (-4433239440186948364541 : Int) * 85365520621797793458164 := rfl
  have hBridge38 : ((q11EdgeS004G014082F01AtanReduced - ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082F01AtanReduced * ((q11EdgeS004G014082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082F01AtanDown_exact : rdn q11EdgeS004G014082F01AtanRatio = q11EdgeS004G014082F01AtanDown := by
  have hBridge1 : q11EdgeS004G014082F01AtanRatio = N3.frac (-4433239440186948364541) (85365520621797793458164) := rfl
  have hInt2 : 0 < (85365520621797793458164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57100317291 : Int) * 85365520621797793458164 ≤ (-4433239440186948364541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15343031258312585222908 rfl
  have hInt4 : (-4433239440186948364541 : Int) * 1099511627776 < ((-57100317291 : Int)+1) * 85365520621797793458164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70022489363485208235255 rfl
  have hBridge5 : (rdn q11EdgeS004G014082F01AtanRatio) = N3.frac (-57100317291) 1099511627776 := root129_rdn_cert (-57100317291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57100317291 : Int) * 1099511627776 = (-57100317291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082F01AtanRatio) = q11EdgeS004G014082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082F01AtanUp_exact : rup q11EdgeS004G014082F01AtanRatio = q11EdgeS004G014082F01AtanUp := by
  have hBridge1 : q11EdgeS004G014082F01AtanRatio = N3.frac (-4433239440186948364541) (85365520621797793458164) := rfl
  have hInt2 : 0 < (85365520621797793458164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57100317290 : Int)-1) * 85365520621797793458164 < (-4433239440186948364541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15343031258312585222907 rfl
  have hInt4 : (-4433239440186948364541 : Int) * 1099511627776 ≤ (-57100317290 : Int) * 85365520621797793458164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70022489363485208235256 rfl
  have hBridge5 : (rup q11EdgeS004G014082F01AtanRatio) = N3.frac (-57100317290) 1099511627776 := root129_rup_cert (-57100317290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082F01AtanUp = N3.frac (-28550158645) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57100317290 : Int) * 549755813888 = (-28550158645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082F01AtanRatio) = q11EdgeS004G014082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082F01AtanH0 : Rat := ((993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G014082F01AtanH1 : Rat := ((821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G014082F01AtanH2 : Rat := ((135785689420259443137983155358617603852299252730114796841478509308711818277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G014082F01AtanH3 : Rat := ((16042869524427389403002492909168947878038982670295 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G014082F01AtanH4 : Rat := ((13268839999648325059559807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G014082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082F01AtanP1 : Rat := ((3260446234732873578681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G014082F01AtanP2 : Rat := ((10630509649583772555754241957036695897699761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G014082F01AtanP3 : Rat := ((34660205160276890547014835893385449841658279387737209720148395241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G014082F01AtanP4 : Rat := ((113007735409893702774874509590770317909415957746658739224109935659052545324650899457121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G014082F01AtanP5 : Rat := ((368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G014082F01AtanP6 : Rat := ((1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G014082F01AtanH6_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 6 0 = q11EdgeS004G014082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082F01AtanH5_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 5 1 = q11EdgeS004G014082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3260446234732873578681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH6)) = q11EdgeS004G014082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F01AtanDown ^ 2) 5 0 q11EdgeS004G014082F01AtanH6 q11EdgeS004G014082F01AtanH5 q11EdgeS004G014082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_996b4ecdf275b906 : q11EdgeS004G014082F01AtanH4 = N3.frac (13268839999648325059559807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanH4_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 4 2 = q11EdgeS004G014082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH4 = N3.frac (13268839999648325059559807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_996b4ecdf275b906
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3260446234732873578681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3260446234732873578681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH5) = N3.frac (-3260446234732873578681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3260446234732873578681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268839999648325059559807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH5)) = N3.frac (13268839999648325059559807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268839999648325059559807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268839999648325059559807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH5)) = q11EdgeS004G014082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F01AtanDown ^ 2) 4 1 q11EdgeS004G014082F01AtanH5 q11EdgeS004G014082F01AtanH4 q11EdgeS004G014082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0a3339ea8c79a06 : q11EdgeS004G014082F01AtanH3 = N3.frac (16042869524427389403002492909168947878038982670295) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanH3_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 3 3 = q11EdgeS004G014082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH3 = N3.frac (16042869524427389403002492909168947878038982670295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0a3339ea8c79a06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F01AtanH4 = N3.frac (13268839999648325059559807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_996b4ecdf275b906
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3260446234732873578681 : Int) * (13268839999648325059559807 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4806926601791813891148607244309334025182186063 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH4) = N3.frac (-4806926601791813891148607244309334025182186063) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4806926601791813891148607244309334025182186063 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16042869524427389403002492909168947878038982670295 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH4)) = N3.frac (16042869524427389403002492909168947878038982670295) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16042869524427389403002492909168947878038982670295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16042869524427389403002492909168947878038982670295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH4)) = q11EdgeS004G014082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F01AtanDown ^ 2) 3 2 q11EdgeS004G014082F01AtanH4 q11EdgeS004G014082F01AtanH3 q11EdgeS004G014082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44f93083164d0627 : q11EdgeS004G014082F01AtanH2 = N3.frac (135785689420259443137983155358617603852299252730114796841478509308711818277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanH2_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 2 4 = q11EdgeS004G014082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH2 = N3.frac (135785689420259443137983155358617603852299252730114796841478509308711818277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44f93083164d0627
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F01AtanH3 = N3.frac (16042869524427389403002492909168947878038982670295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0a3339ea8c79a06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3260446234732873578681 : Int) * (16042869524427389403002492909168947878038982670295 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-52306913535230047986150439717424373283401465861572586777033638163980895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH3) = N3.frac (-52306913535230047986150439717424373283401465861572586777033638163980895) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-52306913535230047986150439717424373283401465861572586777033638163980895 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135785689420259443137983155358617603852299252730114796841478509308711818277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH3)) = N3.frac (135785689420259443137983155358617603852299252730114796841478509308711818277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135785689420259443137983155358617603852299252730114796841478509308711818277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135785689420259443137983155358617603852299252730114796841478509308711818277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH3)) = q11EdgeS004G014082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F01AtanDown ^ 2) 2 3 q11EdgeS004G014082F01AtanH3 q11EdgeS004G014082F01AtanH2 q11EdgeS004G014082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_13c2028c8f869a8d : q11EdgeS004G014082F01AtanH1 = N3.frac (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanH1_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 1 5 = q11EdgeS004G014082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH1 = N3.frac (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13c2028c8f869a8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F01AtanH2 = N3.frac (135785689420259443137983155358617603852299252730114796841478509308711818277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44f93083164d0627
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3260446234732873578681 : Int) * (135785689420259443137983155358617603852299252730114796841478509308711818277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-442721939800892288821266659520459629474699476073156732847934991288689021868765820488783533352637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH2) = N3.frac (-442721939800892288821266659520459629474699476073156732847934991288689021868765820488783533352637) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-442721939800892288821266659520459629474699476073156732847934991288689021868765820488783533352637 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH2)) = N3.frac (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH2)) = q11EdgeS004G014082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F01AtanDown ^ 2) 1 4 q11EdgeS004G014082F01AtanH2 q11EdgeS004G014082F01AtanH1 q11EdgeS004G014082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d08311fa38c0a28 : q11EdgeS004G014082F01AtanH0 = N3.frac (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanH0_exact : hsum (-q11EdgeS004G014082F01AtanDown ^ 2) 0 6 = q11EdgeS004G014082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge8 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (-3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082F01AtanH0 = N3.frac (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d08311fa38c0a28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082F01AtanH1 = N3.frac (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13c2028c8f869a8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3260446234732873578681 : Int) * (821026843010147704855619556896716185233617142679091846231067214037688527359940314297374052870523849 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-892304626302351396236752938958861159396047102805073721321882004370834361429790916957048608636232268415776126651929487723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH1) = N3.frac (-892304626302351396236752938958861159396047102805073721321882004370834361429790916957048608636232268415776126651929487723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-892304626302351396236752938958861159396047102805073721321882004370834361429790916957048608636232268415776126651929487723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH1)) = N3.frac (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082F01AtanDown ^ 2)) * q11EdgeS004G014082F01AtanH1)) = q11EdgeS004G014082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082F01AtanDown ^ 2) 0 5 q11EdgeS004G014082F01AtanH1 q11EdgeS004G014082F01AtanH0 q11EdgeS004G014082F01AtanH1_exact hBridge33
theorem q11EdgeS004G014082F01AtanP0_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e74ceb97dba29230 : q11EdgeS004G014082F01AtanP1 = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanP1_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP1 = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e74ceb97dba29230
  have hBridge2 : q11EdgeS004G014082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge10 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3260446234732873578681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01AtanP0 * (q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3260446234732873578681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3260446234732873578681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F01AtanP0 * (q11EdgeS004G014082F01AtanDown ^ 2)) = q11EdgeS004G014082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01AtanDown ^ 2) 0 q11EdgeS004G014082F01AtanP0 q11EdgeS004G014082F01AtanP1 q11EdgeS004G014082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11e2cecbb6ac76c3 : q11EdgeS004G014082F01AtanP2 = N3.frac (10630509649583772555754241957036695897699761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanP2_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP2 = N3.frac (10630509649583772555754241957036695897699761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11e2cecbb6ac76c3
  have hBridge2 : q11EdgeS004G014082F01AtanP1 = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e74ceb97dba29230
  have hBridge3 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge10 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3260446234732873578681 : Int) * (3260446234732873578681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10630509649583772555754241957036695897699761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01AtanP1 * (q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (10630509649583772555754241957036695897699761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10630509649583772555754241957036695897699761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10630509649583772555754241957036695897699761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F01AtanP1 * (q11EdgeS004G014082F01AtanDown ^ 2)) = q11EdgeS004G014082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01AtanDown ^ 2) 1 q11EdgeS004G014082F01AtanP1 q11EdgeS004G014082F01AtanP2 q11EdgeS004G014082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f4ea77a3b847644 : q11EdgeS004G014082F01AtanP3 = N3.frac (34660205160276890547014835893385449841658279387737209720148395241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanP3_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP3 = N3.frac (34660205160276890547014835893385449841658279387737209720148395241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f4ea77a3b847644
  have hBridge2 : q11EdgeS004G014082F01AtanP2 = N3.frac (10630509649583772555754241957036695897699761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_11e2cecbb6ac76c3
  have hBridge3 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge10 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10630509649583772555754241957036695897699761 : Int) * (3260446234732873578681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34660205160276890547014835893385449841658279387737209720148395241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01AtanP2 * (q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (34660205160276890547014835893385449841658279387737209720148395241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34660205160276890547014835893385449841658279387737209720148395241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34660205160276890547014835893385449841658279387737209720148395241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F01AtanP2 * (q11EdgeS004G014082F01AtanDown ^ 2)) = q11EdgeS004G014082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01AtanDown ^ 2) 2 q11EdgeS004G014082F01AtanP2 q11EdgeS004G014082F01AtanP3 q11EdgeS004G014082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53764fe14fbaeab7 : q11EdgeS004G014082F01AtanP4 = N3.frac (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanP4_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP4 = N3.frac (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53764fe14fbaeab7
  have hBridge2 : q11EdgeS004G014082F01AtanP3 = N3.frac (34660205160276890547014835893385449841658279387737209720148395241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f4ea77a3b847644
  have hBridge3 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge10 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34660205160276890547014835893385449841658279387737209720148395241 : Int) * (3260446234732873578681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01AtanP3 * (q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F01AtanP3 * (q11EdgeS004G014082F01AtanDown ^ 2)) = q11EdgeS004G014082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01AtanDown ^ 2) 3 q11EdgeS004G014082F01AtanP3 q11EdgeS004G014082F01AtanP4 q11EdgeS004G014082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1c44b6af0d8f227 : q11EdgeS004G014082F01AtanP5 = N3.frac (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanP5_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP5 = N3.frac (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1c44b6af0d8f227
  have hBridge2 : q11EdgeS004G014082F01AtanP4 = N3.frac (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53764fe14fbaeab7
  have hBridge3 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge10 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113007735409893702774874509590770317909415957746658739224109935659052545324650899457121 : Int) * (3260446234732873578681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01AtanP4 * (q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F01AtanP4 * (q11EdgeS004G014082F01AtanDown ^ 2)) = q11EdgeS004G014082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01AtanDown ^ 2) 4 q11EdgeS004G014082F01AtanP4 q11EdgeS004G014082F01AtanP5 q11EdgeS004G014082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0fffde2ec71a16b0 : q11EdgeS004G014082F01AtanP6 = N3.frac (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanP6_exact : (q11EdgeS004G014082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G014082F01AtanP6 = N3.frac (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0fffde2ec71a16b0
  have hBridge2 : q11EdgeS004G014082F01AtanP5 = N3.frac (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1c44b6af0d8f227
  have hBridge3 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57100317291 : Int) * (-57100317291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3260446234732873578681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082F01AtanDown ^ 2) = (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanDown) := pow_two q11EdgeS004G014082F01AtanDown
  have hBridge10 : (q11EdgeS004G014082F01AtanDown ^ 2) = N3.frac (3260446234732873578681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368455645412876753021139306984252386121210712268382351726840196707157173235290825665581668584459787379237401 : Int) * (3260446234732873578681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082F01AtanP5 * (q11EdgeS004G014082F01AtanDown ^ 2)) = N3.frac (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082F01AtanP5 * (q11EdgeS004G014082F01AtanDown ^ 2)) = q11EdgeS004G014082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082F01AtanDown ^ 2) 5 q11EdgeS004G014082F01AtanP5 q11EdgeS004G014082F01AtanP6 q11EdgeS004G014082F01AtanP5_exact hBridge19
def q11EdgeS004G014082F01AtanSeries : QI := ⟨((-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731 : Rat) / (5005 * 2 ^ 520)), ((-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G014082F01AtanShifted : QI := ⟨((316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461 : Rat) / (477313995361328125 * 2 ^ 520)), ((316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G014082F01AtanPositive : QI := ⟨((2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G014082F01AtanValue : QI := ⟨((1514801004945 : Rat) / 1099511627776), ((1514801004947 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f55ba0b4aa8100e : q11EdgeS004G014082F01AtanSeries.lo = N3.frac (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3696f3d34f297439 : q11EdgeS004G014082F01AtanSeries.hi = N3.frac (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanSeries_exact : atser q11EdgeS004G014082F01AtanRatio = q11EdgeS004G014082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082F01AtanRatio q11EdgeS004G014082F01AtanDown q11EdgeS004G014082F01AtanUp q11EdgeS004G014082F01AtanH0 q11EdgeS004G014082F01AtanP6 q11EdgeS004G014082F01AtanSeries
    q11EdgeS004G014082F01AtanDown_exact q11EdgeS004G014082F01AtanUp_exact q11EdgeS004G014082F01AtanH0_exact q11EdgeS004G014082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F01AtanDown = N3.frac (-57100317291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082F01AtanUp = N3.frac (-28550158645) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G014082F01AtanH0 = N3.frac (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d08311fa38c0a28
  have hBridge7 : q11EdgeS004G014082F01AtanP6 = N3.frac (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0fffde2ec71a16b0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57100317291 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57100317290 rfl
  have hBridge11 : q11EdgeS004G014082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-57100317291 : Int) * (993273898437157455621292128282200710457540683136445978718481970263778500115054069015456412404216832834406945082855855462037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-56716254757630199740102032060314335354871194790631958430906354067924579321113667346403173131461329301207743426045081631299548105181767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanH0) = N3.frac (-56716254757630199740102032060314335354871194790631958430906354067924579321113667346403173131461329301207743426045081631299548105181767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082F01AtanDown) = N3.frac (57100317291) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57100317291) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57100317291 : Int) * (1201329821752484791932874343631969331987800638263869947300441881510542041442065838150983753004980145870039669762155906187551448081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) = N3.frac (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) / (13 : Rat)) = N3.frac (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-56716254757630199740102032060314335354871194790631958430906354067924579321113667346403173131461329301207743426045081631299548105181767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanH0) - (((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) / (13 : Rat))) = N3.frac (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-56716254757630199740102032060314335354871194790631958430906354067924579321113667346403173131461329301207743426045081631299548105181767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (68596313993207355287019242195018814187684732186119289372414680338756976927736830552933025060370341032334728394175960747518817839811613068571 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-891354681988422581052989995076901640403904386593533298482494232605554830075758269778691713011944256842746654191713040622186251606990397530537795971867836009061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanH0) + (((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) / (13 : Rat))) = N3.frac (-891354681988422581052989995076901640403904386593533298482494232605554830075758269778691713011944256842746654191713040622186251606990397530537795971867836009061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28550158645 : Int) * 1099511627776 - (-57100317291 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G014082F01AtanUp - q11EdgeS004G014082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-891354681988422581052989995076901640403904386593533298482494232605554830075758269778691713011944256842746654191713040622186251606990397530537795971867836009061 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanH0) + (((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F01AtanUp - q11EdgeS004G014082F01AtanDown)) = N3.frac (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082F01AtanSeries.lo = N3.frac (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f55ba0b4aa8100e
  have hBridge53 : q11EdgeS004G014082F01AtanSeries.hi = N3.frac (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3696f3d34f297439
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanH0) - (((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) / (13 : Rat))) = q11EdgeS004G014082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082F01AtanDown * q11EdgeS004G014082F01AtanH0) + (((-q11EdgeS004G014082F01AtanDown) * q11EdgeS004G014082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G014082F01AtanUp - q11EdgeS004G014082F01AtanDown)) = q11EdgeS004G014082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_497b8b3c914529a4 : q11EdgeS004G014082F01AtanShifted.lo = N3.frac (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44aedcf8057d69ec : q11EdgeS004G014082F01AtanShifted.hi = N3.frac (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanShifted_exact : atanS q11EdgeS004G014082F01AtanReduced = q11EdgeS004G014082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082F01AtanReduced q11EdgeS004G014082F01AtanRatio q11EdgeS004G014082F01AtanIndex q11EdgeS004G014082F01AtanSeries q11EdgeS004G014082F01AtanShifted
    q11EdgeS004G014082F01AtanIndex_exact q11EdgeS004G014082F01AtanRatio_exact q11EdgeS004G014082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082F01AtanSeries.lo = N3.frac (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f55ba0b4aa8100e
  have hBridge9 : q11EdgeS004G014082F01AtanSeries.hi = N3.frac (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3696f3d34f297439
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-891354681988422633872151769846565211408720876758020222999738015917407646835062130621563947369303782601175950676875635519927115122480173120027532626809898808731 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G014082F01AtanSeries.lo) = N3.frac (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-891354681972798229558658453958836746268789589233261564778456051995504749492833284225898786083242124796913876876058106831923611459398680412262958103909853678181 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G014082F01AtanSeries.hi) = N3.frac (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082F01AtanShifted.lo = N3.frac (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497b8b3c914529a4
  have hBridge21 : q11EdgeS004G014082F01AtanShifted.hi = N3.frac (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44aedcf8057d69ec
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G014082F01AtanSeries.lo) = q11EdgeS004G014082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G014082F01AtanSeries.hi) = q11EdgeS004G014082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c5a6752da015654c : q11EdgeS004G014082F01AtanPositive.lo = N3.frac (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31a80fdca04fba4b : q11EdgeS004G014082F01AtanPositive.hi = N3.frac (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082F01AtanPositive_exact : atanP q11EdgeS004G014082F01AtanMagnitude = q11EdgeS004G014082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082F01AtanMagnitude q11EdgeS004G014082F01AtanReduced q11EdgeS004G014082F01AtanShifted q11EdgeS004G014082F01AtanPositive
    q11EdgeS004G014082F01AtanReduced_exact q11EdgeS004G014082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F01AtanMagnitude = N3.frac (20346783642786948364541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (20346783642786948364541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16368397592136948364540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082F01AtanShifted.lo = N3.frac (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497b8b3c914529a4
  have hBridge24 : q11EdgeS004G014082F01AtanShifted.hi = N3.frac (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44aedcf8057d69ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (316350176234130347294286983128299326426933472640151514788829937063789357020086769072258899447407963979226896244656786133245926317581336592356860161990658872144361483346236587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F01AtanShifted.hi) = N3.frac (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (316350176232640287980717758944579484778505919365600024837341872526824927077359857908081118826931534388511918522266791632545464767670232923930311197219519066080525098420677461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F01AtanShifted.lo) = N3.frac (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082F01AtanPositive.lo = N3.frac (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5a6752da015654c
  have hBridge46 : q11EdgeS004G014082F01AtanPositive.hi = N3.frac (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31a80fdca04fba4b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082F01AtanShifted.hi) = q11EdgeS004G014082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082F01AtanShifted.lo) = q11EdgeS004G014082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082F01AtanValue_exact : atanI q11EdgeS004G014082F01AtanArgument = q11EdgeS004G014082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082F01AtanArgument q11EdgeS004G014082F01AtanMagnitude q11EdgeS004G014082F01AtanPositive q11EdgeS004G014082F01AtanValue
    q11EdgeS004G014082F01AtanMagnitude_exact q11EdgeS004G014082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F01AtanArgument = N3.frac (20346783642786948364541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (20346783642786948364541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20346783642786948364541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082F01AtanPositive.lo = N3.frac (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5a6752da015654c
  have hBridge10 : q11EdgeS004G014082F01AtanPositive.hi = N3.frac (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31a80fdca04fba4b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1514801004945 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 428867636834909606081632718554639356353730278691207879644266568564759605537933787601790377436512160956263115458853217577041355501556719518742715488304926230328577462766665728 rfl
  have hInt13 : (2257135710261480422702709531078967168787447951130062547198701432566501437889324525662030650297023963963737195532882446579001764289055562897321336724522112699353962931336653653 : Int) * 1099511627776 < ((1514801004945 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1209464362417109399859968724707574019330699065353346047492120761167355359562605827117286303772602869697755669946990597963071881399658919704448212570177761769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G014082F01AtanPositive.lo) = N3.frac (1514801004945) 1099511627776 := root129_rdn_cert (1514801004945 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1514801004947 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 428873187935002903514778403290662284767704368990536695821816426439937843171951760058098788533795195090833720628003916062494413205363857888334982879334984579257458715938258943 rfl
  have hInt17 : (2257135710262970482024470415258947105465583511620925104028611643823688637467733373474869005743003091628047556661318016232972319765995885643448451873799330701533753956554626219 : Int) * 1099511627776 ≤ (1514801004947 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1209458811317016102426823039971551090916724975054017231314570903292177121928587854660977892675319835563185064777839899477618823695851781334855945179147703420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G014082F01AtanPositive.hi) = N3.frac (1514801004947) 1099511627776 := root129_rup_cert (1514801004947 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082F01AtanValue.lo = N3.frac (1514801004945) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G014082F01AtanValue.hi = N3.frac (1514801004947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1514801004945 : Int) * 1099511627776 = (1514801004945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082F01AtanPositive.lo) = q11EdgeS004G014082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1514801004947 : Int) * 1099511627776 = (1514801004947 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082F01AtanPositive.hi) = q11EdgeS004G014082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082F01 : EV := ⟨⟨((144134954595 : Rat) / 68719476736), ((288269909191 : Rat) / 137438953472)⟩, ⟨((2876909926317 : Rat) / 2199023255552), ((179806870395 : Rat) / 137438953472)⟩, ⟨((1514801004945 : Rat) / 1099511627776), ((1514801004947 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G014082F01AtU_exact : edge q11EdgeS004G014082F01U q11EdgeS004G014082Y = q11EdgeS004G014082F01 := by
  refine q11Edge082_exact q11EdgeS004G014082F01U q11EdgeS004G014082Y q11EdgeS004G014082F01LogArgument q11EdgeS004G014082F01AtanArgument q11EdgeS004G014082F01LogValue q11EdgeS004G014082F01AtanValue q11EdgeS004G014082F01
    q11EdgeS004G014082F01LogArgument_exact q11EdgeS004G014082F01AtanArgument_exact q11EdgeS004G014082F01LogValue_exact q11EdgeS004G014082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082F01U = N3.frac (20346783642786948364541) (5603632866192731045000) := rfl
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
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (20346783642786948364541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20346783642786948364541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082F01LogValue.lo = N3.frac (2876909926317) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082F01LogValue.hi = N3.frac (179806870395) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2876909926317 : Int) * (2199023255552 : Int) = (2876909926317 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) = N3.frac (2876909926317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (179806870395 : Int) * (137438953472 : Int) = (179806870395 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) = N3.frac (179806870395) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082F01AtanValue.lo = N3.frac (1514801004945) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G014082F01AtanValue.hi = N3.frac (1514801004947) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2876909926317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (677886670765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) - (1 : Rat)) = N3.frac (677886670765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2464503797666664844410767802368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20346783642786948364541 : Int) * (677886670765 : Int) * (2464503797666664844410767802368000 : Int) = (2758562684876920686606532013468773 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) - (1 : Rat))) = N3.frac (2758562684876920686606532013468773) (2464503797666664844410767802368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (1514801004945 : Int) * (9626967959635409548479561728 : Int) = (9416348730599671360100390625 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.lo) = N3.frac (9416348730599671360100390625) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2464503797666664844410767802368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2464503797666664844410767802368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2758562684876920686606532013468773 : Int) * 9626967959635409548479561728 + (9416348730599671360100390625 : Int) * 2464503797666664844410767802368000) * (2464503797666664844410767802368000 : Int) = (5169147959910436554792232013468773 : Int) * 2464503797666664844410767802368000 * 9626967959635409548479561728 := rfl
  have hBridge57 : ((q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.lo)) = N3.frac (5169147959910436554792232013468773) (2464503797666664844410767802368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((179806870395 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (42367916923 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) - (1 : Rat)) = N3.frac (42367916923) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (770157436770832763878364938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20346783642786948364541 : Int) * (42367916923 : Int) * (770157436770832763878364938240000 : Int) = (862050839027852736497563807027343 : Int) * 5603632866192731045000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) - (1 : Rat))) = N3.frac (862050839027852736497563807027343) (770157436770832763878364938240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (1514801004947 : Int) * (9626967959635409548479561728 : Int) = (9416348730612103816508671875 : Int) * 1120726573238546209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.hi) = N3.frac (9416348730612103816508671875) (9626967959635409548479561728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (770157436770832763878364938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9626967959635409548479561728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (770157436770832763878364938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((862050839027852736497563807027343 : Int) * 9626967959635409548479561728 + (9416348730612103816508671875 : Int) * 770157436770832763878364938240000) * (770157436770832763878364938240000 : Int) = (1615358737476821041818257557027343 : Int) * 770157436770832763878364938240000 * 9626967959635409548479561728 := rfl
  have hBridge77 : ((q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.hi)) = N3.frac (1615358737476821041818257557027343) (770157436770832763878364938240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2464503797666664844410767802368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2306159273520 : Int) * 2464503797666664844410767802368000 ≤ (5169147959910436554792232013468773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1876818822720327034914741680078848 rfl
  have hInt80 : (5169147959910436554792232013468773 : Int) * 1099511627776 < ((2306159273520 : Int)+1) * 2464503797666664844410767802368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587684974946337809496026122289151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.lo))) = N3.frac (2306159273520) 1099511627776 := root129_rdn_cert (2306159273520 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (770157436770832763878364938240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2306159273528 : Int)-1) * 770157436770832763878364938240000 < (1615358737476821041818257557027343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483635230900920319000427697799167 rfl
  have hInt84 : (1615358737476821041818257557027343 : Int) * 1099511627776 ≤ (2306159273528 : Int) * 770157436770832763878364938240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 286522205869912444877937240440832 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.hi))) = N3.frac (2306159273528) 1099511627776 := root129_rup_cert (2306159273528 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082F01.g.lo = N3.frac (144134954595) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2306159273520 : Int) * 68719476736 = (144134954595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.lo))) = q11EdgeS004G014082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082F01.g.hi = N3.frac (288269909191) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2306159273528 : Int) * 137438953472 = (288269909191 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082F01AtanValue.hi))) = q11EdgeS004G014082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082F01.l.lo = N3.frac (2876909926317) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2876909926317 : Int) * 2199023255552 = (2876909926317 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.lo) = q11EdgeS004G014082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082F01.l.hi = N3.frac (179806870395) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (179806870395 : Int) * 137438953472 = (179806870395 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082F01LogValue.hi) = q11EdgeS004G014082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082F01.a.lo = N3.frac (1514801004945) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1514801004945 : Int) * 1099511627776 = (1514801004945 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G014082F01AtanValue.lo = q11EdgeS004G014082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082F01.a.hi = N3.frac (1514801004947) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1514801004947 : Int) * 1099511627776 = (1514801004947 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G014082F01AtanValue.hi = q11EdgeS004G014082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082F01_exact : edge (q11EdgeS004G014082X + frequencyEdge 1) q11EdgeS004G014082Y = q11EdgeS004G014082F01 := by
  rw [q11EdgeS004G014082F01U_exact]
  exact q11EdgeS004G014082F01AtU_exact

end Li2Lean.P0.Q11Data
end
