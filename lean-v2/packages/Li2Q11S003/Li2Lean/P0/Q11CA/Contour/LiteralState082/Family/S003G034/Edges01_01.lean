/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082P01U : Rat := ((1254464460340630336727 : Rat) / 653866221742897302500)
def q11EdgeS003G034082P01LogArgument : Rat := ((1668291928158913742984893721138749405072529 : Rat) / 427541035936331745105434107061776506250000)
def q11EdgeS003G034082P01AtanArgument : Rat := ((1254464460340630336727 : Rat) / 307588761012500000000)
theorem q11EdgeS003G034082P01U_exact : q11EdgeS003G034082X - pinnedEdge 1 = q11EdgeS003G034082P01U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (12 : Int) * 1307732443485794605000) * (653866221742897302500 : Int) = (1254464460340630336727 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 1) = N3.frac (1254464460340630336727) (653866221742897302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P01U = N3.frac (1254464460340630336727) (653866221742897302500) := rfl
  have hInt9 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1254464460340630336727 : Int) * 653866221742897302500 = (1254464460340630336727 : Int) * 653866221742897302500 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 1) = q11EdgeS003G034082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P01LogArgument_exact : q11EdgeS003G034082P01U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P01LogArgument := by
  have hBridge1 : q11EdgeS003G034082P01U = N3.frac (1254464460340630336727) (653866221742897302500) := rfl
  have hInt2 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254464460340630336727 : Int) * (1254464460340630336727 : Int) * (427541035936331745105434107061776506250000 : Int) = (1573681082257708902959737471138749405072529 : Int) * 653866221742897302500 * 653866221742897302500 := rfl
  have hBridge6 : (q11EdgeS003G034082P01U * q11EdgeS003G034082P01U) = N3.frac (1573681082257708902959737471138749405072529) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01U ^ 2) = (q11EdgeS003G034082P01U * q11EdgeS003G034082P01U) := pow_two q11EdgeS003G034082P01U
  have hBridge8 : (q11EdgeS003G034082P01U ^ 2) = N3.frac (1573681082257708902959737471138749405072529) (427541035936331745105434107061776506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1573681082257708902959737471138749405072529 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 427541035936331745105434107061776506250000) * (427541035936331745105434107061776506250000 : Int) = (1668291928158913742984893721138749405072529 : Int) * 427541035936331745105434107061776506250000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P01U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (1668291928158913742984893721138749405072529) (427541035936331745105434107061776506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P01LogArgument = N3.frac (1668291928158913742984893721138749405072529) (427541035936331745105434107061776506250000) := rfl
  have hInt23 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1668291928158913742984893721138749405072529 : Int) * 427541035936331745105434107061776506250000 = (1668291928158913742984893721138749405072529 : Int) * 427541035936331745105434107061776506250000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P01U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P01AtanArgument_exact : q11EdgeS003G034082P01U / q11EdgeS003G034082Y = q11EdgeS003G034082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P01U = N3.frac (1254464460340630336727) (653866221742897302500) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1254464460340630336727 : Int) * 261546488697158921 * (307588761012500000000 : Int) = (1254464460340630336727 : Int) * 653866221742897302500 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P01U / q11EdgeS003G034082Y) = N3.frac (1254464460340630336727) (307588761012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P01AtanArgument = N3.frac (1254464460340630336727) (307588761012500000000) := rfl
  have hInt10 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1254464460340630336727 : Int) * 307588761012500000000 = (1254464460340630336727 : Int) * 307588761012500000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P01U / q11EdgeS003G034082Y) = q11EdgeS003G034082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P01LogK : Int := 2
def q11EdgeS003G034082P01LogDown : Rat := ((1072590827169 : Rat) / 1099511627776)
def q11EdgeS003G034082P01LogUp : Rat := ((536295413585 : Rat) / 549755813888)
def q11EdgeS003G034082P01LogY : Rat := ((-26920800607 : Rat) / 2172102454945)
theorem q11EdgeS003G034082P01LogK_exact : logRed q11EdgeS003G034082P01LogArgument = q11EdgeS003G034082P01LogK := by
  have hBridge1 : q11EdgeS003G034082P01LogArgument = N3.frac (1668291928158913742984893721138749405072529) (427541035936331745105434107061776506250000) := rfl
  have hInt2 : (427541035936331745105434107061776506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-123117480003164330744727858936343996810431 : Int) * 1668291928158913742984893721138749405072529 + (480412126182742675295771089401870120782515 : Int) * 427541035936331745105434107061776506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P01LogArgument.num = (1668291928158913742984893721138749405072529 : Int) ∧ q11EdgeS003G034082P01LogArgument.den = (427541035936331745105434107061776506250000 : Nat) := N3.canonical hInt2 (-123117480003164330744727858936343996810431) (480412126182742675295771089401870120782515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1668291928158913742984893721138749405072529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1668291928158913742984893721138749405072529 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1668291928158913742984893721138749405072529 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 427541035936331745105434107061776506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (427541035936331745105434107061776506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 427541035936331745105434107061776506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1668291928158913742984893721138749405072529 : Int) * 1 * (1710164143745326980421736428247106025000000 : Int) = (1668291928158913742984893721138749405072529 : Int) * 427541035936331745105434107061776506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P01LogArgument / pow2z (2 : Int)) = N3.frac (1668291928158913742984893721138749405072529) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1668291928158913742984893721138749405072529 : Int) * 3 ≤ (4 : Int) * 1710164143745326980421736428247106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1835780790504566692732264549572175884782413 rfl
  have hBridge42 : (q11EdgeS003G034082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt45 : (2 : Int) * 1710164143745326980421736428247106025000000 ≤ (1668291928158913742984893721138749405072529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584547496986087268111208306922036165217587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1668291928158913742984893721138749405072529 : Int) - (Nat.log2 427541035936331745105434107061776506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G034082P01LogDown_exact : rdn (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK) = q11EdgeS003G034082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogArgument = N3.frac (1668291928158913742984893721138749405072529) (427541035936331745105434107061776506250000) := rfl
  have hInt10 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1668291928158913742984893721138749405072529 : Int) * 1 * (1710164143745326980421736428247106025000000 : Int) = (1668291928158913742984893721138749405072529 : Int) * 427541035936331745105434107061776506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK) = N3.frac (1668291928158913742984893721138749405072529) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1710164143745326980421736428247106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1072590827169 : Int) * 1710164143745326980421736428247106025000000 ≤ (1668291928158913742984893721138749405072529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1004016744374052266765110635054358905965504 rfl
  have hInt18 : (1668291928158913742984893721138749405072529 : Int) * 1099511627776 < ((1072590827169 : Int)+1) * 1710164143745326980421736428247106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706147399371274713656625793192747119034495 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK)) = N3.frac (1072590827169) 1099511627776 := root129_rdn_cert (1072590827169 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P01LogDown = N3.frac (1072590827169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1072590827169 : Int) * 1099511627776 = (1072590827169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK)) = q11EdgeS003G034082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P01LogUp_exact : rup (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK) = q11EdgeS003G034082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogArgument = N3.frac (1668291928158913742984893721138749405072529) (427541035936331745105434107061776506250000) := rfl
  have hInt10 : (427541035936331745105434107061776506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1668291928158913742984893721138749405072529 : Int) * 1 * (1710164143745326980421736428247106025000000 : Int) = (1668291928158913742984893721138749405072529 : Int) * 427541035936331745105434107061776506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK) = N3.frac (1668291928158913742984893721138749405072529) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1710164143745326980421736428247106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1072590827170 : Int)-1) * 1710164143745326980421736428247106025000000 < (1668291928158913742984893721138749405072529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004016744374052266765110635054358905965503 rfl
  have hInt18 : (1668291928158913742984893721138749405072529 : Int) * 1099511627776 ≤ (1072590827170 : Int) * 1710164143745326980421736428247106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706147399371274713656625793192747119034496 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK)) = N3.frac (1072590827170) 1099511627776 := root129_rup_cert (1072590827170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P01LogUp = N3.frac (536295413585) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1072590827170 : Int) * 549755813888 = (536295413585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P01LogArgument / pow2z q11EdgeS003G034082P01LogK)) = q11EdgeS003G034082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P01LogY_exact : logCoordinate q11EdgeS003G034082P01LogDown = q11EdgeS003G034082P01LogY := by
  have hBridge1 : q11EdgeS003G034082P01LogDown = N3.frac (1072590827169) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1072590827169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-26920800607 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P01LogDown - (1 : Rat)) = N3.frac (-26920800607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1072590827169 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2172102454945 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P01LogDown + (1 : Rat)) = N3.frac (2172102454945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26920800607 : Int) * 1099511627776 * (2172102454945 : Int) = (-26920800607 : Int) * 1099511627776 * (2172102454945 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P01LogDown - (1 : Rat)) / (q11EdgeS003G034082P01LogDown + (1 : Rat))) = N3.frac (-26920800607) (2172102454945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P01LogDown = ((q11EdgeS003G034082P01LogDown - (1 : Rat)) / (q11EdgeS003G034082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P01LogDown = N3.frac (-26920800607) (2172102454945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt23 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26920800607 : Int) * 2172102454945 = (-26920800607 : Int) * 2172102454945 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P01LogDown = q11EdgeS003G034082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P01LogH0 : Rat := ((1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612 : Rat) / 1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125)
def q11EdgeS003G034082P01LogH1 : Rat := ((114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863 : Rat) / 343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125)
def q11EdgeS003G034082P01LogH2 : Rat := ((14557698579882227329676758966688655432895721009290059041863046747166827474912 : Rat) / 72780506440576327597537414819742736274562432979021012478738056101315840203125)
def q11EdgeS003G034082P01LogH3 : Rat := ((2203983355489928162199053047084203763841255308478063 : Rat) / 15426040256862857805682516187274917224672229958883125)
def q11EdgeS003G034082P01LogH4 : Rat := ((51904842388106949968599316 : Rat) / 467084878403031479740349475)
def q11EdgeS003G034082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P01LogP1 : Rat := ((724729505321851568449 : Rat) / 4718029074778095754953025)
def q11EdgeS003G034082P01LogP2 : Rat := ((525232855884055680874623207603081332265601 : Rat) / 22259798350451454265054135912373617928819956650625)
def q11EdgeS003G034082P01LogP3 : Rat := ((380651747823635029459934543688439461896536609892501192499622849 : Rat) / 105022375816127456850703340288229056673250264038991359998179013133211890625)
def q11EdgeS003G034082P01LogP4 : Rat := ((275869552900121204271048935643941859733742692902356372507012138132066233791607891201 : Rat) / 495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625)
def q11EdgeS003G034082P01LogP5 : Rat := ((199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249 : Rat) / 2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625)
def q11EdgeS003G034082P01LogP6 : Rat := ((144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801 : Rat) / 11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625)
theorem q11EdgeS003G034082P01LogH6_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 6 0 = q11EdgeS003G034082P01LogH6 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P01LogH5_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 5 1 = q11EdgeS003G034082P01LogH5 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (724729505321851568449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4718029074778095754953025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH6)) = q11EdgeS003G034082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 5 0 q11EdgeS003G034082P01LogH6 q11EdgeS003G034082P01LogH5 q11EdgeS003G034082P01LogH6_exact hBridge32
theorem q11EdgeS003G034082P01LogH4_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 4 2 = q11EdgeS003G034082P01LogH4 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH4 = N3.frac (51904842388106949968599316) (467084878403031479740349475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51898319822559053304483275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (724729505321851568449 : Int) * (1 : Int) * (51898319822559053304483275 : Int) = (724729505321851568449 : Int) * 4718029074778095754953025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH5) = N3.frac (724729505321851568449) (51898319822559053304483275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51898319822559053304483275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467084878403031479740349475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51898319822559053304483275 + (724729505321851568449 : Int) * 9) * (467084878403031479740349475 : Int) = (51904842388106949968599316 : Int) * 9 * 51898319822559053304483275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH5)) = N3.frac (51904842388106949968599316) (467084878403031479740349475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467084878403031479740349475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467084878403031479740349475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51904842388106949968599316 : Int) * 467084878403031479740349475 = (51904842388106949968599316 : Int) * 467084878403031479740349475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH5)) = q11EdgeS003G034082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 4 1 q11EdgeS003G034082P01LogH5 q11EdgeS003G034082P01LogH4 q11EdgeS003G034082P01LogH5_exact hBridge32
theorem q11EdgeS003G034082P01LogH3_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 3 3 = q11EdgeS003G034082P01LogH3 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH3 = N3.frac (2203983355489928162199053047084203763841255308478063) (15426040256862857805682516187274917224672229958883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P01LogH4 = N3.frac (51904842388106949968599316) (467084878403031479740349475) := rfl
  have hInt19 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467084878403031479740349475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2203720036694693972240359455324988174953175708411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (724729505321851568449 : Int) * (51904842388106949968599316 : Int) * (2203720036694693972240359455324988174953175708411875 : Int) = (37616970747741422670513108459369841154228580884 : Int) * 4718029074778095754953025 * 467084878403031479740349475 := rfl
  have hBridge23 : ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH4) = N3.frac (37616970747741422670513108459369841154228580884) (2203720036694693972240359455324988174953175708411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2203720036694693972240359455324988174953175708411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15426040256862857805682516187274917224672229958883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2203720036694693972240359455324988174953175708411875 + (37616970747741422670513108459369841154228580884 : Int) * 7) * (15426040256862857805682516187274917224672229958883125 : Int) = (2203983355489928162199053047084203763841255308478063 : Int) * 7 * 2203720036694693972240359455324988174953175708411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH4)) = N3.frac (2203983355489928162199053047084203763841255308478063) (15426040256862857805682516187274917224672229958883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15426040256862857805682516187274917224672229958883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15426040256862857805682516187274917224672229958883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2203983355489928162199053047084203763841255308478063 : Int) * 15426040256862857805682516187274917224672229958883125 = (2203983355489928162199053047084203763841255308478063 : Int) * 15426040256862857805682516187274917224672229958883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH4)) = q11EdgeS003G034082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 3 2 q11EdgeS003G034082P01LogH4 q11EdgeS003G034082P01LogH3 q11EdgeS003G034082P01LogH4_exact hBridge32
theorem q11EdgeS003G034082P01LogH2_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 2 4 = q11EdgeS003G034082P01LogH2 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH2 = N3.frac (14557698579882227329676758966688655432895721009290059041863046747166827474912) (72780506440576327597537414819742736274562432979021012478738056101315840203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P01LogH3 = N3.frac (2203983355489928162199053047084203763841255308478063) (15426040256862857805682516187274917224672229958883125) := rfl
  have hInt19 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15426040256862857805682516187274917224672229958883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (724729505321851568449 : Int) * (2203983355489928162199053047084203763841255308478063 : Int) * (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) = (1597291766961810169276002740108177983234413485856546115435526903659434287 : Int) * 4718029074778095754953025 * 15426040256862857805682516187274917224672229958883125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH3) = N3.frac (1597291766961810169276002740108177983234413485856546115435526903659434287) (72780506440576327597537414819742736274562432979021012478738056101315840203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72780506440576327597537414819742736274562432979021012478738056101315840203125 + (1597291766961810169276002740108177983234413485856546115435526903659434287 : Int) * 5) * (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) = (14557698579882227329676758966688655432895721009290059041863046747166827474912 : Int) * 5 * 72780506440576327597537414819742736274562432979021012478738056101315840203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH3)) = N3.frac (14557698579882227329676758966688655432895721009290059041863046747166827474912) (72780506440576327597537414819742736274562432979021012478738056101315840203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14557698579882227329676758966688655432895721009290059041863046747166827474912 : Int) * 72780506440576327597537414819742736274562432979021012478738056101315840203125 = (14557698579882227329676758966688655432895721009290059041863046747166827474912 : Int) * 72780506440576327597537414819742736274562432979021012478738056101315840203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH3)) = q11EdgeS003G034082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 2 3 q11EdgeS003G034082P01LogH3 q11EdgeS003G034082P01LogH2 q11EdgeS003G034082P01LogH3_exact hBridge32
theorem q11EdgeS003G034082P01LogH1_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 1 5 = q11EdgeS003G034082P01LogH1 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH1 = N3.frac (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863) (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P01LogH2 = N3.frac (14557698579882227329676758966688655432895721009290059041863046747166827474912) (72780506440576327597537414819742736274562432979021012478738056101315840203125) := rfl
  have hInt19 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72780506440576327597537414819742736274562432979021012478738056101315840203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (724729505321851568449 : Int) * (14557698579882227329676758966688655432895721009290059041863046747166827474912 : Int) * (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) = (10550393690422667691876984119688618618609744898613297767530906949473510774942824648423813398251488 : Int) * 4718029074778095754953025 * 72780506440576327597537414819742736274562432979021012478738056101315840203125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH2) = N3.frac (10550393690422667691876984119688618618609744898613297767530906949473510774942824648423813398251488) (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 + (10550393690422667691876984119688618618609744898613297767530906949473510774942824648423813398251488 : Int) * 3) * (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) = (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863 : Int) * 3 * 343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH2)) = N3.frac (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863) (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863 : Int) * 343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 = (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863 : Int) * 343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH2)) = q11EdgeS003G034082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 1 4 q11EdgeS003G034082P01LogH2 q11EdgeS003G034082P01LogH1 q11EdgeS003G034082P01LogH2_exact hBridge32
theorem q11EdgeS003G034082P01LogH0_exact : hsum (q11EdgeS003G034082P01LogY ^ 2) 0 6 = q11EdgeS003G034082P01LogH0 := by
  have hBridge1 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt2 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge6 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge8 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P01LogH0 = N3.frac (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612) (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P01LogH1 = N3.frac (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863) (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125) := rfl
  have hInt19 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (724729505321851568449 : Int) * (114470732214928279343049820280596967578525809294685845790618743937806080471867876373715286693675985863 : Int) * (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) = (82960317131955110203670359920901393402143761697043805443063157846198738672928169977603660768019979364606303274412900836487 : Int) * 4718029074778095754953025 * 343380545463713570026073829889431836879721598649361697478553639092569820883278800647200588640833203125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH1) = N3.frac (82960317131955110203670359920901393402143761697043805443063157846198738672928169977603660768019979364606303274412900836487) (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 + (82960317131955110203670359920901393402143761697043805443063157846198738672928169977603660768019979364606303274412900836487 : Int) * 1) * (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) = (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612 : Int) * 1 * 1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH1)) = N3.frac (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612) (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612 : Int) * 1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 = (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612 : Int) * 1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P01LogY ^ 2) * q11EdgeS003G034082P01LogH1)) = q11EdgeS003G034082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 0 5 q11EdgeS003G034082P01LogH1 q11EdgeS003G034082P01LogH0 q11EdgeS003G034082P01LogH1_exact hBridge32
theorem q11EdgeS003G034082P01LogP0_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P01LogP0 := by
  have hBridge1 : q11EdgeS003G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P01LogP1_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P01LogP1 := by
  have hBridge1 : q11EdgeS003G034082P01LogP1 = N3.frac (724729505321851568449) (4718029074778095754953025) := rfl
  have hBridge2 : q11EdgeS003G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt4 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge8 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge10 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (724729505321851568449 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 1 * 4718029074778095754953025 := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogP0 * (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (724729505321851568449 : Int) * 4718029074778095754953025 = (724729505321851568449 : Int) * 4718029074778095754953025 := rfl
  have hBridge19 : (q11EdgeS003G034082P01LogP0 * (q11EdgeS003G034082P01LogY ^ 2)) = q11EdgeS003G034082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 0 q11EdgeS003G034082P01LogP0 q11EdgeS003G034082P01LogP1 q11EdgeS003G034082P01LogP0_exact hBridge19
theorem q11EdgeS003G034082P01LogP2_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P01LogP2 := by
  have hBridge1 : q11EdgeS003G034082P01LogP2 = N3.frac (525232855884055680874623207603081332265601) (22259798350451454265054135912373617928819956650625) := rfl
  have hBridge2 : q11EdgeS003G034082P01LogP1 = N3.frac (724729505321851568449) (4718029074778095754953025) := rfl
  have hBridge3 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt4 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge8 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge10 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge9.trans hBridge8
  have hInt11 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22259798350451454265054135912373617928819956650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (724729505321851568449 : Int) * (724729505321851568449 : Int) * (22259798350451454265054135912373617928819956650625 : Int) = (525232855884055680874623207603081332265601 : Int) * 4718029074778095754953025 * 4718029074778095754953025 := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogP1 * (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (525232855884055680874623207603081332265601) (22259798350451454265054135912373617928819956650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22259798350451454265054135912373617928819956650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22259798350451454265054135912373617928819956650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (525232855884055680874623207603081332265601 : Int) * 22259798350451454265054135912373617928819956650625 = (525232855884055680874623207603081332265601 : Int) * 22259798350451454265054135912373617928819956650625 := rfl
  have hBridge19 : (q11EdgeS003G034082P01LogP1 * (q11EdgeS003G034082P01LogY ^ 2)) = q11EdgeS003G034082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 1 q11EdgeS003G034082P01LogP1 q11EdgeS003G034082P01LogP2 q11EdgeS003G034082P01LogP1_exact hBridge19
theorem q11EdgeS003G034082P01LogP3_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P01LogP3 := by
  have hBridge1 : q11EdgeS003G034082P01LogP3 = N3.frac (380651747823635029459934543688439461896536609892501192499622849) (105022375816127456850703340288229056673250264038991359998179013133211890625) := rfl
  have hBridge2 : q11EdgeS003G034082P01LogP2 = N3.frac (525232855884055680874623207603081332265601) (22259798350451454265054135912373617928819956650625) := rfl
  have hBridge3 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt4 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge8 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge10 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge9.trans hBridge8
  have hInt11 : (22259798350451454265054135912373617928819956650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105022375816127456850703340288229056673250264038991359998179013133211890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (525232855884055680874623207603081332265601 : Int) * (724729505321851568449 : Int) * (105022375816127456850703340288229056673250264038991359998179013133211890625 : Int) = (380651747823635029459934543688439461896536609892501192499622849 : Int) * 22259798350451454265054135912373617928819956650625 * 4718029074778095754953025 := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogP2 * (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (380651747823635029459934543688439461896536609892501192499622849) (105022375816127456850703340288229056673250264038991359998179013133211890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105022375816127456850703340288229056673250264038991359998179013133211890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105022375816127456850703340288229056673250264038991359998179013133211890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380651747823635029459934543688439461896536609892501192499622849 : Int) * 105022375816127456850703340288229056673250264038991359998179013133211890625 = (380651747823635029459934543688439461896536609892501192499622849 : Int) * 105022375816127456850703340288229056673250264038991359998179013133211890625 := rfl
  have hBridge19 : (q11EdgeS003G034082P01LogP2 * (q11EdgeS003G034082P01LogY ^ 2)) = q11EdgeS003G034082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 2 q11EdgeS003G034082P01LogP2 q11EdgeS003G034082P01LogP3 q11EdgeS003G034082P01LogP2_exact hBridge19
theorem q11EdgeS003G034082P01LogP4_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P01LogP4 := by
  have hBridge1 : q11EdgeS003G034082P01LogP4 = N3.frac (275869552900121204271048935643941859733742692902356372507012138132066233791607891201) (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625) := rfl
  have hBridge2 : q11EdgeS003G034082P01LogP3 = N3.frac (380651747823635029459934543688439461896536609892501192499622849) (105022375816127456850703340288229056673250264038991359998179013133211890625) := rfl
  have hBridge3 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt4 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge8 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge10 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge9.trans hBridge8
  have hInt11 : (105022375816127456850703340288229056673250264038991359998179013133211890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380651747823635029459934543688439461896536609892501192499622849 : Int) * (724729505321851568449 : Int) * (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 : Int) = (275869552900121204271048935643941859733742692902356372507012138132066233791607891201 : Int) * 105022375816127456850703340288229056673250264038991359998179013133211890625 * 4718029074778095754953025 := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogP3 * (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (275869552900121204271048935643941859733742692902356372507012138132066233791607891201) (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275869552900121204271048935643941859733742692902356372507012138132066233791607891201 : Int) * 495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 = (275869552900121204271048935643941859733742692902356372507012138132066233791607891201 : Int) * 495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 := rfl
  have hBridge19 : (q11EdgeS003G034082P01LogP3 * (q11EdgeS003G034082P01LogY ^ 2)) = q11EdgeS003G034082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 3 q11EdgeS003G034082P01LogP3 q11EdgeS003G034082P01LogP4 q11EdgeS003G034082P01LogP3_exact hBridge19
theorem q11EdgeS003G034082P01LogP5_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P01LogP5 := by
  have hBridge1 : q11EdgeS003G034082P01LogP5 = N3.frac (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249) (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625) := rfl
  have hBridge2 : q11EdgeS003G034082P01LogP4 = N3.frac (275869552900121204271048935643941859733742692902356372507012138132066233791607891201) (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625) := rfl
  have hBridge3 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt4 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge8 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge10 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge9.trans hBridge8
  have hInt11 : (495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (275869552900121204271048935643941859733742692902356372507012138132066233791607891201 : Int) * (724729505321851568449 : Int) * (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 : Int) = (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249 : Int) * 495498622602761284308908845439295579913018179869208798670351571562149813684384993718904168312890625 * 4718029074778095754953025 := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogP4 * (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249) (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249 : Int) * 2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 = (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249 : Int) * 2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 := rfl
  have hBridge19 : (q11EdgeS003G034082P01LogP4 * (q11EdgeS003G034082P01LogY ^ 2)) = q11EdgeS003G034082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 4 q11EdgeS003G034082P01LogP4 q11EdgeS003G034082P01LogP5 q11EdgeS003G034082P01LogP4_exact hBridge19
theorem q11EdgeS003G034082P01LogP6_exact : (q11EdgeS003G034082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P01LogP6 := by
  have hBridge1 : q11EdgeS003G034082P01LogP6 = N3.frac (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801) (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625) := rfl
  have hBridge2 : q11EdgeS003G034082P01LogP5 = N3.frac (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249) (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625) := rfl
  have hBridge3 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hInt4 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge8 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge10 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge9.trans hBridge8
  have hInt11 : (2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199930804606665203099589567196850657913049522984762790420218854396775945151492818591175909501647196317249 : Int) * (724729505321851568449 : Int) * (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 : Int) = (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801 : Int) * 2337776907952326666883291488800714218097166171619560434630975048886508537779159183802826135420564509268151433785298837890625 * 4718029074778095754953025 := rfl
  have hBridge15 : (q11EdgeS003G034082P01LogP5 * (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801) (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801 : Int) * 11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 = (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801 : Int) * 11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 := rfl
  have hBridge19 : (q11EdgeS003G034082P01LogP5 * (q11EdgeS003G034082P01LogY ^ 2)) = q11EdgeS003G034082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01LogY ^ 2) 5 q11EdgeS003G034082P01LogP5 q11EdgeS003G034082P01LogP6 q11EdgeS003G034082P01LogP5_exact hBridge19
def q11EdgeS003G034082P01LogPositive : QI := ⟨((1496990919867 : Rat) / 1099511627776), ((1496990919869 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P01LogPositive_exact : logPos q11EdgeS003G034082P01LogArgument q11EdgeS003G034082P01LogK = q11EdgeS003G034082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P01LogArgument q11EdgeS003G034082P01LogK q11EdgeS003G034082P01LogDown q11EdgeS003G034082P01LogUp q11EdgeS003G034082P01LogY q11EdgeS003G034082P01LogH0 q11EdgeS003G034082P01LogP6 q11EdgeS003G034082P01LogPositive
    q11EdgeS003G034082P01LogDown_exact q11EdgeS003G034082P01LogUp_exact q11EdgeS003G034082P01LogY_exact q11EdgeS003G034082P01LogH0_exact q11EdgeS003G034082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P01LogDown = N3.frac (1072590827169) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082P01LogUp = N3.frac (536295413585) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082P01LogY = N3.frac (-26920800607) (2172102454945) := rfl
  have hBridge7 : q11EdgeS003G034082P01LogH0 = N3.frac (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612) (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125) := rfl
  have hBridge8 : q11EdgeS003G034082P01LogP6 = N3.frac (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801) (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1072590827169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072590827168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2172102454945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172102454944 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26920800607 : Int) * 1 < (0 : Int) * 2172102454945 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26920800606 rfl
  have hBridge16 : q11EdgeS003G034082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082P01LogY) = N3.frac (26920800607) (2172102454945) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26920800607) (2172102454945))
  have hInt18 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26920800607 : Int) * (1620162357528094335260324672098815854534738300694052425004708772036196615419630242545336115507219224902193549916486507559039612 : Int) * (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) = (-43616067777980873000229409935654877820740006547910595044356585888090266470360127393230041723365769422629041634223234772002703675066644484 : Int) * 2172102454945 * 1620079397210962380150121001738894953141336156932355381199265708878350416680957314375358511846451204922828943613212094658203125 := rfl
  have hBridge22 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0) = N3.frac (-43616067777980873000229409935654877820740006547910595044356585888090266470360127393230041723365769422629041634223234772002703675066644484) (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-43616067777980873000229409935654877820740006547910595044356585888090266470360127393230041723365769422629041634223234772002703675066644484 : Int) * (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) = (-87232135555961746000458819871309755641480013095821190088713171776180532940720254786460083446731538845258083268446469544005407350133288968 : Int) * 1 * 3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) = N3.frac (-87232135555961746000458819871309755641480013095821190088713171776180532940720254786460083446731538845258083268446469544005407350133288968) (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23957637191970473795881886961922501227783832756981221486634022423603278319577629351917991991246413641153045487094743091194065060583676237650967114256676025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26920800607 : Int) * (144895753121188235387015762874771853418712178415765801680921132363603814414992838144480074838383362256006922815495007242876801 : Int) * (23957637191970473795881886961922501227783832756981221486634022423603278319577629351917991991246413641153045487094743091194065060583676237650967114256676025390625 : Int) = (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * 2172102454945 * 11029699422063913308405796260602642715634230111093495422960683809855606433224020137551620740105352342534339553487651560449014775598314053886962890625 := rfl
  have hBridge32 : ((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) = N3.frac (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207) (23957637191970473795881886961922501227783832756981221486634022423603278319577629351917991991246413641153045487094743091194065060583676237650967114256676025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2172102454945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26920800607 : Int) * (-26920800607 : Int) * (4718029074778095754953025 : Int) = (724729505321851568449 : Int) * 2172102454945 * 2172102454945 := rfl
  have hBridge37 : (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) = N3.frac (724729505321851568449) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082P01LogY ^ 2) = (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogY) := pow_two q11EdgeS003G034082P01LogY
  have hBridge39 : (q11EdgeS003G034082P01LogY ^ 2) = N3.frac (724729505321851568449) (4718029074778095754953025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4718029074778095754953025 - (724729505321851568449 : Int) * 1) * (4718029074778095754953025 : Int) = (4717304345272773903384576 : Int) * 1 * 4718029074778095754953025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2)) = N3.frac (4717304345272773903384576) (4718029074778095754953025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23957637191970473795881886961922501227783832756981221486634022423603278319577629351917991991246413641153045487094743091194065060583676237650967114256676025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4718029074778095754953025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23953957094566319120596965997391488243182958179356153507337885204380979980266321287425578825117443375960810909566668623830142705114510811237352000716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4717304345272773903384576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * 4718029074778095754953025 * (23953957094566319120596965997391488243182958179356153507337885204380979980266321287425578825117443375960810909566668623830142705114510811237352000716800000000000 : Int) = (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * 23957637191970473795881886961922501227783832756981221486634022423603278319577629351917991991246413641153045487094743091194065060583676237650967114256676025390625 * (4717304345272773903384576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))) = N3.frac (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207) (23953957094566319120596965997391488243182958179356153507337885204380979980266321287425578825117443375960810909566668623830142705114510811237352000716800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23953957094566319120596965997391488243182958179356153507337885204380979980266321287425578825117443375960810909566668623830142705114510811237352000716800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * (11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 : Int) = (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * 1 * 23953957094566319120596965997391488243182958179356153507337885204380979980266321287425578825117443375960810909566668623830142705114510811237352000716800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2)))) = N3.frac (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207) (11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G034082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((536295413585 : Int) * 1099511627776 - (1072590827169 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G034082P01LogUp - q11EdgeS003G034082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1072590827169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1072590827169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1072590827169 : Int) = (1 : Int) * 1099511627776 * (1072590827169 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082P01LogUp - q11EdgeS003G034082P01LogDown) / q11EdgeS003G034082P01LogDown) = N3.frac (1) (1072590827169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (553336408884481971685789914539743378417526333943127146019505148221200637544152021739530870860212941984694732010990045210476296488145199739582831216558080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-87232135555961746000458819871309755641480013095821190088713171776180532940720254786460083446731538845258083268446469544005407350133288968 : Int) * 11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 - (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * 3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125) * (553336408884481971685789914539743378417526333943127146019505148221200637544152021739530870860212941984694732010990045210476296488145199739582831216558080000000000 : Int) = (-13716684403518732839264277183164189827394816312673565032375142918875893284212517434663440105287087167690091228565591971239676022844164463043905325202187754979749 : Int) * 3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 * 11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) = N3.frac (-13716684403518732839264277183164189827394816312673565032375142918875893284212517434663440105287087167690091228565591971239676022844164463043905325202187754979749) (553336408884481971685789914539743378417526333943127146019505148221200637544152021739530870860212941984694732010990045210476296488145199739582831216558080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (553336408884481971685789914539743378417526333943127146019505148221200637544152021739530870860212941984694732010990045210476296488145199739582831216558080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13716684403518732839264277183164189827394816312673565032375142918875893284212517434663440105287087167690091228565591971239676022844164463043905325202187754979749 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 553336408884481971685789914539743378417526333943127146019505148221200637544152021739530870860212941984694732010990045210476296488145199739582831216558080000000000) * (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 : Int) = (36785666945086365693332604705999989507724455660533084180098695945706371252321238163244205900281733927401866776769379360769338756451819836475128467985945784060647083921039 : Int) * 553336408884481971685789914539743378417526333943127146019505148221200637544152021739530870860212941984694732010990045210476296488145199739582831216558080000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogK : Rat) * L2.lo)) = N3.frac (36785666945086365693332604705999989507724455660533084180098695945706371252321238163244205900281733927401866776769379360769338756451819836475128467985945784060647083921039) (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-87232135555961746000458819871309755641480013095821190088713171776180532940720254786460083446731538845258083268446469544005407350133288968 : Int) * 11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 + (3900709678576606391768032829117726176500981837853440292261583240453232911810654547020571952408556245520212057127580139989507180787018207 : Int) * 3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125) * (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 : Int) = (-68583422017593664196319583787949446744821084732200772772382171140770378131647562321860111132830179316049732638585947103212949776250429373194851473693415172487111 : Int) * 3518978435887747171990118165515856341609767006030260903804106344486020622434671061387470362796178527099030017696558969344048728494970703125 * 11976978547283159560298482998695744121591479089678076753668942602190489990133160643712789412558721687980405454783334311915071352557255405618676000358400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) = N3.frac (-68583422017593664196319583787949446744821084732200772772382171140770378131647562321860111132830179316049732638585947103212949776250429373194851473693415172487111) (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1072590827169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-68583422017593664196319583787949446744821084732200772772382171140770378131647562321860111132830179316049732638585947103212949776250429373194851473693415172487111 : Int) * 1072590827169 + (1 : Int) * 2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000) * (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 : Int) = (-68583422015014225724218530888823849773119133934266154611728551024599960853341673297426877877546673209617076956423978688607463350638797439564339265411815172487111 : Int) * 2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 * 1072590827169 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogUp - q11EdgeS003G034082P01LogDown) / q11EdgeS003G034082P01LogDown)) = N3.frac (-68583422015014225724218530888823849773119133934266154611728551024599960853341673297426877877546673209617076956423978688607463350638797439564339265411815172487111) (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-68583422015014225724218530888823849773119133934266154611728551024599960853341673297426877877546673209617076956423978688607463350638797439564339265411815172487111 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000) * (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 : Int) = (36785666945111555522215770908303133248747042054815301995863563395991632746734480012444423957159959345822068806994048409474786647894123794754034232883217030152516833063281 : Int) * 2766682044422409858428949572698716892087631669715635730097525741106003187720760108697654354301064709923473660054950226052381482440725998697914156082790400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogUp - q11EdgeS003G034082P01LogDown) / q11EdgeS003G034082P01LogDown)) + ((q11EdgeS003G034082P01LogK : Rat) * L2.hi)) = N3.frac (36785666945111555522215770908303133248747042054815301995863563395991632746734480012444423957159959345822068806994048409474786647894123794754034232883217030152516833063281) (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1496990919867 : Int) * 27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 ≤ (36785666945086365693332604705999989507724455660533084180098695945706371252321238163244205900281733927401866776769379360769338756451819836475128467985945784060647083921039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21852747223470340069483038249741200040305210596060929858400400122187653709755929622702612538520333609556513893084641416766539835755062155805541759374670345889267543179264 rfl
  have hInt115 : (36785666945086365693332604705999989507724455660533084180098695945706371252321238163244205900281733927401866776769379360769338756451819836475128467985945784060647083921039 : Int) * 1099511627776 < ((1496990919867 : Int)+1) * 27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165632116592256204237172421144707108988067428505825318333249693300658670329618313797918265201001448289908568389481884526248078705152675228776171121329654110732456820735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogK : Rat) * L2.lo))) = N3.frac (1496990919867) 1099511627776 := root129_rdn_cert (1496990919867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1496990919869 : Int)-1) * 27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 < (36785666945111555522215770908303133248747042054815301995863563395991632746734480012444423957159959345822068806994048409474786647894123794754034232883217030152516833063281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22530877642136715014840522472705446049843782314510859417693371570817216952966461138527464552254027166815908164622954794348317476302516291080293039950256664648548725293055 rfl
  have hInt119 : (36785666945111555522215770908303133248747042054815301995863563395991632746734480012444423957159959345822068806994048409474786647894123794754034232883217030152516833063281 : Int) * 1099511627776 ≤ (1496990919869 : Int) * 27018379340062596273720210670885907149293278024566755176733649815488312380085547936500530803721335057846422461474123301292787914460214831034317930496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4487501697925881258879688198180461099449495710055895759040278244671095427119086797973066251467307891030514296851168506944470438157698539954024890545743335351451274706944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogUp - q11EdgeS003G034082P01LogDown) / q11EdgeS003G034082P01LogDown)) + ((q11EdgeS003G034082P01LogK : Rat) * L2.hi))) = N3.frac (1496990919869) 1099511627776 := root129_rup_cert (1496990919869 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082P01LogPositive.lo = N3.frac (1496990919867) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G034082P01LogPositive.hi = N3.frac (1496990919869) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1496990919867 : Int) * 1099511627776 = (1496990919867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogK : Rat) * L2.lo))) = q11EdgeS003G034082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1496990919869 : Int) * 1099511627776 = (1496990919869 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082P01LogY * q11EdgeS003G034082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P01LogY) * q11EdgeS003G034082P01LogP6) / ((1 : Rat) - (q11EdgeS003G034082P01LogY ^ 2))))) + ((q11EdgeS003G034082P01LogUp - q11EdgeS003G034082P01LogDown) / q11EdgeS003G034082P01LogDown)) + ((q11EdgeS003G034082P01LogK : Rat) * L2.hi))) = q11EdgeS003G034082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082P01LogValue : QI := ⟨((1496990919867 : Rat) / 1099511627776), ((1496990919869 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P01LogValue_exact : logI q11EdgeS003G034082P01LogArgument = q11EdgeS003G034082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P01LogArgument q11EdgeS003G034082P01LogK q11EdgeS003G034082P01LogPositive q11EdgeS003G034082P01LogValue q11EdgeS003G034082P01LogK_exact q11EdgeS003G034082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P01LogArgument = N3.frac (1668291928158913742984893721138749405072529) (427541035936331745105434107061776506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (427541035936331745105434107061776506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427541035936331745105434107061776506249999 rfl
  have hInt7 : (0 : Int) * 427541035936331745105434107061776506250000 < (1668291928158913742984893721138749405072529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1668291928158913742984893721138749405072528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P01LogPositive.lo = N3.frac (1496990919867) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082P01LogPositive.hi = N3.frac (1496990919869) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082P01LogValue.lo = N3.frac (1496990919867) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082P01LogValue.hi = N3.frac (1496990919869) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1496990919867 : Int) * 1099511627776 = (1496990919867 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082P01LogPositive.lo = q11EdgeS003G034082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1496990919869 : Int) * 1099511627776 = (1496990919869 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082P01LogPositive.hi = q11EdgeS003G034082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P01AtanMagnitude : Rat := ((1254464460340630336727 : Rat) / 307588761012500000000)
def q11EdgeS003G034082P01AtanReduced : Rat := ((307588761012500000000 : Rat) / 1254464460340630336727)
def q11EdgeS003G034082P01AtanRatio : Rat := ((-24109416290630336727 : Rat) / 5325446602375021346908)
def q11EdgeS003G034082P01AtanDown : Rat := ((-622215035 : Rat) / 137438953472)
def q11EdgeS003G034082P01AtanUp : Rat := ((-4977720279 : Rat) / 1099511627776)
def q11EdgeS003G034082P01AtanIndex : Nat := 1
theorem q11EdgeS003G034082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P01AtanArgument = q11EdgeS003G034082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P01AtanArgument = N3.frac (1254464460340630336727) (307588761012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt5 : (0 : Int) * 307588761012500000000 ≤ (1254464460340630336727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1254464460340630336727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P01AtanMagnitude = N3.frac (1254464460340630336727) (307588761012500000000) := rfl
  have hInt8 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254464460340630336727 : Int) * 307588761012500000000 = (1254464460340630336727 : Int) * 307588761012500000000 := rfl
  have hBridge11 : q11EdgeS003G034082P01AtanArgument = q11EdgeS003G034082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P01AtanMagnitude = q11EdgeS003G034082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P01AtanMagnitude = N3.frac (1254464460340630336727) (307588761012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt5 : (1 : Int) * 307588761012500000000 < (1254464460340630336727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946875699328130336726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (307588761012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 307588761012500000000 * (1254464460340630336727 : Int) = (307588761012500000000 : Int) * 1 * (1254464460340630336727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P01AtanMagnitude) = N3.frac (307588761012500000000) (1254464460340630336727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P01AtanReduced = N3.frac (307588761012500000000) (1254464460340630336727) := rfl
  have hInt14 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (307588761012500000000 : Int) * 1254464460340630336727 = (307588761012500000000 : Int) * 1254464460340630336727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P01AtanMagnitude) = q11EdgeS003G034082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P01AtanIndex_exact : atIdx q11EdgeS003G034082P01AtanReduced = q11EdgeS003G034082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P01AtanReduced = N3.frac (307588761012500000000) (1254464460340630336727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1254464460340630336727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254464460340630336726 rfl
  have hInt12 : (1 : Int) * 1254464460340630336727 ≤ (307588761012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206245627759369663273 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1254464460340630336727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254464460340630336726 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (307588761012500000000 : Int) * 8 < (3 : Int) * 1254464460340630336727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1302683292921891010180 rfl
  have hBridge25 : q11EdgeS003G034082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P01AtanIndex]
theorem q11EdgeS003G034082P01AtanRatio_exact : (q11EdgeS003G034082P01AtanReduced - (q11EdgeS003G034082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P01AtanReduced * ((q11EdgeS003G034082P01AtanIndex : Rat) / 4)) = q11EdgeS003G034082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P01AtanReduced = N3.frac (307588761012500000000) (1254464460340630336727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5017857841362521346908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((307588761012500000000 : Int) * 4 - (1 : Int) * 1254464460340630336727) * (5017857841362521346908 : Int) = (-24109416290630336727 : Int) * 1254464460340630336727 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P01AtanReduced - ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-24109416290630336727) (5017857841362521346908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307588761012500000000 : Int) * (1 : Int) * (1254464460340630336727 : Int) = (76897190253125000000 : Int) * 1254464460340630336727 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P01AtanReduced * ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (76897190253125000000) (1254464460340630336727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1254464460340630336727 + (76897190253125000000 : Int) * 1) * (1254464460340630336727 : Int) = (1331361650593755336727 : Int) * 1 * 1254464460340630336727 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P01AtanReduced * ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1331361650593755336727) (1254464460340630336727) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5017857841362521346908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1254464460340630336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5325446602375021346908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1331361650593755336727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-24109416290630336727 : Int) * 1254464460340630336727 * (5325446602375021346908 : Int) = (-24109416290630336727 : Int) * 5017857841362521346908 * (1331361650593755336727 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P01AtanReduced - ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P01AtanReduced * ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-24109416290630336727) (5325446602375021346908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P01AtanRatio = N3.frac (-24109416290630336727) (5325446602375021346908) := rfl
  have hInt35 : (5325446602375021346908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5325446602375021346908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-24109416290630336727 : Int) * 5325446602375021346908 = (-24109416290630336727 : Int) * 5325446602375021346908 := rfl
  have hBridge38 : ((q11EdgeS003G034082P01AtanReduced - ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P01AtanReduced * ((q11EdgeS003G034082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P01AtanDown_exact : rdn q11EdgeS003G034082P01AtanRatio = q11EdgeS003G034082P01AtanDown := by
  have hBridge1 : q11EdgeS003G034082P01AtanRatio = N3.frac (-24109416290630336727) (5325446602375021346908) := rfl
  have hInt2 : 0 < (5325446602375021346908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-4977720280 : Int) * 5325446602375021346908 ≤ (-24109416290630336727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2259066492146100765088 rfl
  have hInt4 : (-24109416290630336727 : Int) * 1099511627776 < ((-4977720280 : Int)+1) * 5325446602375021346908 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3066380110228920581819 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P01AtanRatio) = N3.frac (-4977720280) 1099511627776 := root129_rdn_cert (-4977720280 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4977720280 : Int) * 137438953472 = (-622215035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P01AtanRatio) = q11EdgeS003G034082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P01AtanUp_exact : rup q11EdgeS003G034082P01AtanRatio = q11EdgeS003G034082P01AtanUp := by
  have hBridge1 : q11EdgeS003G034082P01AtanRatio = N3.frac (-24109416290630336727) (5325446602375021346908) := rfl
  have hInt2 : 0 < (5325446602375021346908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-4977720279 : Int)-1) * 5325446602375021346908 < (-24109416290630336727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259066492146100765087 rfl
  have hInt4 : (-24109416290630336727 : Int) * 1099511627776 ≤ (-4977720279 : Int) * 5325446602375021346908 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3066380110228920581820 rfl
  have hBridge5 : (rup q11EdgeS003G034082P01AtanRatio) = N3.frac (-4977720279) 1099511627776 := root129_rup_cert (-4977720279 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P01AtanUp = N3.frac (-4977720279) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-4977720279 : Int) * 1099511627776 = (-4977720279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P01AtanRatio) = q11EdgeS003G034082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P01AtanH0 : Rat := ((1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS003G034082P01AtanH1 : Rat := ((29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351 : Rat) / (693 * 2 ^ 296))
def q11EdgeS003G034082P01AtanH2 : Rat := ((4670742381730796309162243260954563701053986380055990163472159901122797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G034082P01AtanH3 : Rat := ((35323817296292583888825810423320283544699117519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G034082P01AtanH4 : Rat := ((207780640882316368941599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G034082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P01AtanP1 : Rat := ((387151549780051225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G034082P01AtanP2 : Rat := ((149886322497095481724674963624000625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G034082P01AtanP3 : Rat := ((58028722045583073225213493149848313647450251932015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G034082P01AtanP4 : Rat := ((22465909671703311124163411837257149961716490560797879057080530000390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G034082P01AtanP5 : Rat := ((8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G034082P01AtanP6 : Rat := ((3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G034082P01AtanH6_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 6 0 = q11EdgeS003G034082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P01AtanH5_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 5 1 = q11EdgeS003G034082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-387151549780051225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH6)) = q11EdgeS003G034082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P01AtanDown ^ 2) 5 0 q11EdgeS003G034082P01AtanH6 q11EdgeS003G034082P01AtanH5 q11EdgeS003G034082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_729b89851a83788c : q11EdgeS003G034082P01AtanH4 = N3.frac (207780640882316368941599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanH4_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 4 2 = q11EdgeS003G034082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH4 = N3.frac (207780640882316368941599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_729b89851a83788c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-387151549780051225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-387151549780051225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH5) = N3.frac (-387151549780051225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-387151549780051225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207780640882316368941599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH5)) = N3.frac (207780640882316368941599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207780640882316368941599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207780640882316368941599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH5)) = q11EdgeS003G034082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P01AtanDown ^ 2) 4 1 q11EdgeS003G034082P01AtanH5 q11EdgeS003G034082P01AtanH4 q11EdgeS003G034082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b23133e6bcc3a035 : q11EdgeS003G034082P01AtanH3 = N3.frac (35323817296292583888825810423320283544699117519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanH3_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 3 3 = q11EdgeS003G034082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH3 = N3.frac (35323817296292583888825810423320283544699117519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b23133e6bcc3a035
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P01AtanH4 = N3.frac (207780640882316368941599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_729b89851a83788c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-387151549780051225 : Int) * (207780640882316368941599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-80442597131881052395331507817297253408775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH4) = N3.frac (-80442597131881052395331507817297253408775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-80442597131881052395331507817297253408775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323817296292583888825810423320283544699117519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH4)) = N3.frac (35323817296292583888825810423320283544699117519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323817296292583888825810423320283544699117519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323817296292583888825810423320283544699117519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH4)) = q11EdgeS003G034082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P01AtanDown ^ 2) 3 2 q11EdgeS003G034082P01AtanH4 q11EdgeS003G034082P01AtanH3 q11EdgeS003G034082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b13ff8ec37905f40 : q11EdgeS003G034082P01AtanH2 = N3.frac (4670742381730796309162243260954563701053986380055990163472159901122797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanH2_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 2 4 = q11EdgeS003G034082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH2 = N3.frac (4670742381730796309162243260954563701053986380055990163472159901122797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b13ff8ec37905f40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P01AtanH3 = N3.frac (35323817296292583888825810423320283544699117519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b23133e6bcc3a035
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-387151549780051225 : Int) * (35323817296292583888825810423320283544699117519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-13675670610407052763420574317462630729778229832803775808114910775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH3) = N3.frac (-13675670610407052763420574317462630729778229832803775808114910775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-13675670610407052763420574317462630729778229832803775808114910775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670742381730796309162243260954563701053986380055990163472159901122797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH3)) = N3.frac (4670742381730796309162243260954563701053986380055990163472159901122797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670742381730796309162243260954563701053986380055990163472159901122797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670742381730796309162243260954563701053986380055990163472159901122797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH3)) = q11EdgeS003G034082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P01AtanDown ^ 2) 2 3 q11EdgeS003G034082P01AtanH3 q11EdgeS003G034082P01AtanH2 q11EdgeS003G034082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_35674c350ed589bc : q11EdgeS003G034082P01AtanH1 = N3.frac (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanH1_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 1 5 = q11EdgeS003G034082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH1 = N3.frac (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_35674c350ed589bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P01AtanH2 = N3.frac (4670742381730796309162243260954563701053986380055990163472159901122797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b13ff8ec37905f40
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-387151549780051225 : Int) * (4670742381730796309162243260954563701053986380055990163472159901122797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-361657030342089081724834130396171426987565168802255033082600123939957256405853935055265 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH2) = N3.frac (-361657030342089081724834130396171426987565168802255033082600123939957256405853935055265) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-361657030342089081724834130396171426987565168802255033082600123939957256405853935055265 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH2)) = N3.frac (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH2)) = q11EdgeS003G034082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P01AtanDown ^ 2) 1 4 q11EdgeS003G034082P01AtanH2 q11EdgeS003G034082P01AtanH1 q11EdgeS003G034082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48731a29465a34d8 : q11EdgeS003G034082P01AtanH0 = N3.frac (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanH0_exact : hsum (-q11EdgeS003G034082P01AtanDown ^ 2) 0 6 = q11EdgeS003G034082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge8 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (-387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P01AtanH0 = N3.frac (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48731a29465a34d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P01AtanH1 = N3.frac (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_35674c350ed589bc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-387151549780051225 : Int) * (29409345251298800781418959792280001028753587368383152363526195137429940058076767841587744351 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-11385873592056920774092323092126737464197305234456867112893981820062523009002838724763435743776775624984379975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH1) = N3.frac (-11385873592056920774092323092126737464197305234456867112893981820062523009002838724763435743776775624984379975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-11385873592056920774092323092126737464197305234456867112893981820062523009002838724763435743776775624984379975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH1)) = N3.frac (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P01AtanDown ^ 2)) * q11EdgeS003G034082P01AtanH1)) = q11EdgeS003G034082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P01AtanDown ^ 2) 0 5 q11EdgeS003G034082P01AtanH1 q11EdgeS003G034082P01AtanH0 q11EdgeS003G034082P01AtanH1_exact hBridge33
theorem q11EdgeS003G034082P01AtanP0_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1855559a1ad14d70 : q11EdgeS003G034082P01AtanP1 = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanP1_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP1 = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1855559a1ad14d70
  have hBridge2 : q11EdgeS003G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge10 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (387151549780051225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01AtanP0 * (q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387151549780051225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (387151549780051225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P01AtanP0 * (q11EdgeS003G034082P01AtanDown ^ 2)) = q11EdgeS003G034082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01AtanDown ^ 2) 0 q11EdgeS003G034082P01AtanP0 q11EdgeS003G034082P01AtanP1 q11EdgeS003G034082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0708d8ed2743aa0 : q11EdgeS003G034082P01AtanP2 = N3.frac (149886322497095481724674963624000625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanP2_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP2 = N3.frac (149886322497095481724674963624000625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d0708d8ed2743aa0
  have hBridge2 : q11EdgeS003G034082P01AtanP1 = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1855559a1ad14d70
  have hBridge3 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge10 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387151549780051225 : Int) * (387151549780051225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (149886322497095481724674963624000625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01AtanP1 * (q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (149886322497095481724674963624000625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149886322497095481724674963624000625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (149886322497095481724674963624000625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P01AtanP1 * (q11EdgeS003G034082P01AtanDown ^ 2)) = q11EdgeS003G034082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01AtanDown ^ 2) 1 q11EdgeS003G034082P01AtanP1 q11EdgeS003G034082P01AtanP2 q11EdgeS003G034082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5e78eb1a72f83d36 : q11EdgeS003G034082P01AtanP3 = N3.frac (58028722045583073225213493149848313647450251932015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanP3_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP3 = N3.frac (58028722045583073225213493149848313647450251932015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5e78eb1a72f83d36
  have hBridge2 : q11EdgeS003G034082P01AtanP2 = N3.frac (149886322497095481724674963624000625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d0708d8ed2743aa0
  have hBridge3 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge10 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149886322497095481724674963624000625 : Int) * (387151549780051225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (58028722045583073225213493149848313647450251932015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01AtanP2 * (q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (58028722045583073225213493149848313647450251932015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58028722045583073225213493149848313647450251932015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (58028722045583073225213493149848313647450251932015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P01AtanP2 * (q11EdgeS003G034082P01AtanDown ^ 2)) = q11EdgeS003G034082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01AtanDown ^ 2) 2 q11EdgeS003G034082P01AtanP2 q11EdgeS003G034082P01AtanP3 q11EdgeS003G034082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d46914a740cd196 : q11EdgeS003G034082P01AtanP4 = N3.frac (22465909671703311124163411837257149961716490560797879057080530000390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanP4_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP4 = N3.frac (22465909671703311124163411837257149961716490560797879057080530000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5d46914a740cd196
  have hBridge2 : q11EdgeS003G034082P01AtanP3 = N3.frac (58028722045583073225213493149848313647450251932015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5e78eb1a72f83d36
  have hBridge3 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge10 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58028722045583073225213493149848313647450251932015625 : Int) * (387151549780051225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (22465909671703311124163411837257149961716490560797879057080530000390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01AtanP3 * (q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (22465909671703311124163411837257149961716490560797879057080530000390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22465909671703311124163411837257149961716490560797879057080530000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (22465909671703311124163411837257149961716490560797879057080530000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P01AtanP3 * (q11EdgeS003G034082P01AtanDown ^ 2)) = q11EdgeS003G034082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01AtanDown ^ 2) 3 q11EdgeS003G034082P01AtanP3 q11EdgeS003G034082P01AtanP4 q11EdgeS003G034082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79db9e3e6a6428a1 : q11EdgeS003G034082P01AtanP5 = N3.frac (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanP5_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP5 = N3.frac (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79db9e3e6a6428a1
  have hBridge2 : q11EdgeS003G034082P01AtanP4 = N3.frac (22465909671703311124163411837257149961716490560797879057080530000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5d46914a740cd196
  have hBridge3 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge10 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22465909671703311124163411837257149961716490560797879057080530000390625 : Int) * (387151549780051225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01AtanP4 * (q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P01AtanP4 * (q11EdgeS003G034082P01AtanDown ^ 2)) = q11EdgeS003G034082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01AtanDown ^ 2) 4 q11EdgeS003G034082P01AtanP4 q11EdgeS003G034082P01AtanP5 q11EdgeS003G034082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c845b0272fc6c0ab : q11EdgeS003G034082P01AtanP6 = N3.frac (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanP6_exact : (q11EdgeS003G034082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P01AtanP6 = N3.frac (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c845b0272fc6c0ab
  have hBridge2 : q11EdgeS003G034082P01AtanP5 = N3.frac (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_79db9e3e6a6428a1
  have hBridge3 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-622215035 : Int) * (-622215035 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (387151549780051225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P01AtanDown ^ 2) = (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanDown) := pow_two q11EdgeS003G034082P01AtanDown
  have hBridge10 : (q11EdgeS003G034082P01AtanDown ^ 2) = N3.frac (387151549780051225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8697711746618578730300311900878838022835770487102429117514709143269713424282082509765625 : Int) * (387151549780051225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P01AtanP5 * (q11EdgeS003G034082P01AtanDown ^ 2)) = N3.frac (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P01AtanP5 * (q11EdgeS003G034082P01AtanDown ^ 2)) = q11EdgeS003G034082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P01AtanDown ^ 2) 5 q11EdgeS003G034082P01AtanP5 q11EdgeS003G034082P01AtanP6 q11EdgeS003G034082P01AtanP5_exact hBridge19
def q11EdgeS003G034082P01AtanSeries : QI := ⟨((-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955 : Rat) / (693 * 2 ^ 481)), ((-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669 : Rat) / (693 * 2 ^ 481))⟩
def q11EdgeS003G034082P01AtanShifted : QI := ⟨((496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921 : Rat) / (330448150634765625 * 2 ^ 481)), ((496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS003G034082P01AtanPositive : QI := ⟨((2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233 : Rat) / (330448150634765625 * 2 ^ 481)), ((2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559 : Rat) / (330448150634765625 * 2 ^ 481))⟩
def q11EdgeS003G034082P01AtanValue : QI := ⟨((731364811893 : Rat) / 549755813888), ((365682405947 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_178a591387a221ea : q11EdgeS003G034082P01AtanSeries.lo = N3.frac (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955) (((693 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e18b1e8db57163e : q11EdgeS003G034082P01AtanSeries.hi = N3.frac (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669) (((693 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanSeries_exact : atser q11EdgeS003G034082P01AtanRatio = q11EdgeS003G034082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P01AtanRatio q11EdgeS003G034082P01AtanDown q11EdgeS003G034082P01AtanUp q11EdgeS003G034082P01AtanH0 q11EdgeS003G034082P01AtanP6 q11EdgeS003G034082P01AtanSeries
    q11EdgeS003G034082P01AtanDown_exact q11EdgeS003G034082P01AtanUp_exact q11EdgeS003G034082P01AtanH0_exact q11EdgeS003G034082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P01AtanDown = N3.frac (-622215035) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G034082P01AtanUp = N3.frac (-4977720279) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P01AtanH0 = N3.frac (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48731a29465a34d8
  have hBridge7 : q11EdgeS003G034082P01AtanP6 = N3.frac (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c845b0272fc6c0ab
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-622215035 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622215034 rfl
  have hBridge11 : q11EdgeS003G034082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-622215035 : Int) * (1666589584225368764252893802537718686673196161241674389622643412728524492387120816113306884186036407494333096508857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-1036977096479423273537521066197289721448516783028854073797656707843398312529009612147169806909555589800360729945916836064995 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanH0) = N3.frac (-1036977096479423273537521066197289721448516783028854073797656707843398312529009612147169806909555589800360729945916836064995) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G034082P01AtanDown) = N3.frac (622215035) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-622215035) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (622215035 : Int) * (3367332582243538970260930933938079518023582092979810696791619208694350299723142918611752552996875244140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2095204960517303978904769100192864835139826262808806166997571733644427476044495861414013766174290084923592529296875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) = N3.frac (2095204960517303978904769100192864835139826262808806166997571733644427476044495861414013766174290084923592529296875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2095204960517303978904769100192864835139826262808806166997571733644427476044495861414013766174290084923592529296875 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (161169612347484921454213007707143448856909712523754320538274748741879036618807373954924135859560775763353271484375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) / (13 : Rat)) = N3.frac (161169612347484921454213007707143448856909712523754320538274748741879036618807373954924135859560775763353271484375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-1036977096479423273537521066197289721448516783028854073797656707843398312529009612147169806909555589800360729945916836064995 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (161169612347484921454213007707143448856909712523754320538274748741879036618807373954924135859560775763353271484375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanH0) - (((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) / (13 : Rat))) = N3.frac (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-1036977096479423273537521066197289721448516783028854073797656707843398312529009612147169806909555589800360729945916836064995 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (161169612347484921454213007707143448856909712523754320538274748741879036618807373954924135859560775763353271484375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-19587943535671643353240050857333739655838536656212416823301264607557737641296540695313980021790121375304862933217147031307422602075903288942014205 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanH0) + (((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) / (13 : Rat))) = N3.frac (-19587943535671643353240050857333739655838536656212416823301264607557737641296540695313980021790121375304862933217147031307422602075903288942014205) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-4977720279 : Int) * 137438953472 - (-622215035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G034082P01AtanUp - q11EdgeS003G034082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-19587943535671643353240050857333739655838536656212416823301264607557737641296540695313980021790121375304862933217147031307422602075903288942014205 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 481 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669 : Int) * ((693 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanH0) + (((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P01AtanUp - q11EdgeS003G034082P01AtanDown)) = N3.frac (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G034082P01AtanSeries.lo = N3.frac (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_178a591387a221ea
  have hBridge53 : q11EdgeS003G034082P01AtanSeries.hi = N3.frac (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e18b1e8db57163e
  have hInt54 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955 : Int) * ((693 * 2 ^ 481 : Nat) : Int) = (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955 : Int) * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanH0) - (((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) / (13 : Rat))) = q11EdgeS003G034082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669 : Int) * ((693 * 2 ^ 481 : Nat) : Int) = (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669 : Int) * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G034082P01AtanDown * q11EdgeS003G034082P01AtanH0) + (((-q11EdgeS003G034082P01AtanDown) * q11EdgeS003G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P01AtanUp - q11EdgeS003G034082P01AtanDown)) = q11EdgeS003G034082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_91568d954655cce9 : q11EdgeS003G034082P01AtanShifted.lo = N3.frac (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbed3ebcc7bbcc26 : q11EdgeS003G034082P01AtanShifted.hi = N3.frac (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanShifted_exact : atanS q11EdgeS003G034082P01AtanReduced = q11EdgeS003G034082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P01AtanReduced q11EdgeS003G034082P01AtanRatio q11EdgeS003G034082P01AtanIndex q11EdgeS003G034082P01AtanSeries q11EdgeS003G034082P01AtanShifted
    q11EdgeS003G034082P01AtanIndex_exact q11EdgeS003G034082P01AtanRatio_exact q11EdgeS003G034082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P01AtanSeries.lo = N3.frac (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_178a591387a221ea
  have hBridge9 : q11EdgeS003G034082P01AtanSeries.hi = N3.frac (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e18b1e8db57163e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 481 : Nat) : Int) + (-19587943535671643353240050857557120738552150757347956051983365427673414502854464183580028823546365720058529953518671883608773837283910923219357955 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921 : Int) * 1000000000000000000000 * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P01AtanSeries.lo) = N3.frac (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 481 : Nat) : Int) + (-19587943531736493072483366676469041227194887106938405393955081671814982109795110799512536577531915139799877379048331191673497123107626109812092669 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407 : Int) * 1000000000000000000000 * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P01AtanSeries.hi) = N3.frac (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P01AtanShifted.lo = N3.frac (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91568d954655cce9
  have hBridge21 : q11EdgeS003G034082P01AtanShifted.hi = N3.frac (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cbed3ebcc7bbcc26
  have hInt22 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P01AtanSeries.lo) = q11EdgeS003G034082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P01AtanSeries.hi) = q11EdgeS003G034082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a00794472d81a070 : q11EdgeS003G034082P01AtanPositive.lo = N3.frac (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fc9f579e0f85652 : q11EdgeS003G034082P01AtanPositive.hi = N3.frac (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P01AtanPositive_exact : atanP q11EdgeS003G034082P01AtanMagnitude = q11EdgeS003G034082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P01AtanMagnitude q11EdgeS003G034082P01AtanReduced q11EdgeS003G034082P01AtanShifted q11EdgeS003G034082P01AtanPositive
    q11EdgeS003G034082P01AtanReduced_exact q11EdgeS003G034082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P01AtanMagnitude = N3.frac (1254464460340630336727) (307588761012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt7 : (1 : Int) * 307588761012500000000 < (1254464460340630336727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946875699328130336726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P01AtanShifted.lo = N3.frac (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91568d954655cce9
  have hBridge24 : q11EdgeS003G034082P01AtanShifted.hi = N3.frac (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cbed3ebcc7bbcc26
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (496087976704650767447437170034354010867802286589854835075820691997141949051919727678788181442621401324854561573501318616128495228237231563011854176099167541629407 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P01AtanShifted.hi) = N3.frac (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) - (496087976702774341566332619118366991340010762097878951755220469501430750043340026981771931449286230159754396639265583468656916168996497475986475436464182987877921 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P01AtanShifted.lo) = N3.frac (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P01AtanPositive.lo = N3.frac (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a00794472d81a070
  have hBridge46 : q11EdgeS003G034082P01AtanPositive.hi = N3.frac (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6fc9f579e0f85652
  have hInt47 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P01AtanShifted.hi) = q11EdgeS003G034082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P01AtanShifted.lo) = q11EdgeS003G034082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P01AtanValue_exact : atanI q11EdgeS003G034082P01AtanArgument = q11EdgeS003G034082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P01AtanArgument q11EdgeS003G034082P01AtanMagnitude q11EdgeS003G034082P01AtanPositive q11EdgeS003G034082P01AtanValue
    q11EdgeS003G034082P01AtanMagnitude_exact q11EdgeS003G034082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P01AtanArgument = N3.frac (1254464460340630336727) (307588761012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (307588761012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307588761012499999999 rfl
  have hInt7 : (0 : Int) * 307588761012500000000 ≤ (1254464460340630336727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1254464460340630336727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P01AtanPositive.lo = N3.frac (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a00794472d81a070
  have hBridge10 : q11EdgeS003G034082P01AtanPositive.hi = N3.frac (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6fc9f579e0f85652
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1462729623786 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) ≤ (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113191556704323770273870999245072919088482863447328667811339318997165055241716786215721330623378662848306222610971436920637551218237543887850502840647963333623808 rfl
  have hInt13 : (2744703717094808970948202048878579180072167058242061887634966329828840407482849272609825495840220796014010768710032808816149857664848578351669887837958502589427233 : Int) * 1099511627776 < ((1462729623786 : Int)+1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1949960513693036665543320010511648815801290040821722891203358493102656621968230394287525100177059203375753896319020084596682554473430758378517497159352036666376191 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P01AtanPositive.lo) = N3.frac (1462729623786) 1099511627776 := root129_rdn_cert (1462729623786 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1462729623788 : Int)-1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) < (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113191572583541609295171231772811448255315941977540507943054603173092071692092026749975431384332455461113150713293578028167362243950455391940544542344650669686783 rfl
  have hInt17 : (2744703717096685396839622360146553001779044537782821379630015416845896864286502462367340854219605703081627165798270733294741737318739270046281867106051828654510559 : Int) * 1099511627776 ≤ (1462729623788 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1949960497813818826522019777983910286634456962291511051071643208926729605517855153753270999416105410762946968216697943489152743447717846874427455457655349330313216 rfl
  have hBridge18 : (rup q11EdgeS003G034082P01AtanPositive.hi) = N3.frac (1462729623788) 1099511627776 := root129_rup_cert (1462729623788 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P01AtanValue.lo = N3.frac (731364811893) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G034082P01AtanValue.hi = N3.frac (365682405947) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462729623786 : Int) * 549755813888 = (731364811893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P01AtanPositive.lo) = q11EdgeS003G034082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1462729623788 : Int) * 274877906944 = (365682405947 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P01AtanPositive.hi) = q11EdgeS003G034082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P01 : EV := ⟨⟨((3663549513 : Rat) / 274877906944), ((1831774757 : Rat) / 137438953472)⟩, ⟨((1496990919867 : Rat) / 2199023255552), ((1496990919869 : Rat) / 2199023255552)⟩, ⟨((731364811893 : Rat) / 549755813888), ((365682405947 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G034082P01AtU_exact : edge q11EdgeS003G034082P01U q11EdgeS003G034082Y = q11EdgeS003G034082P01 := by
  refine q11Edge082_exact q11EdgeS003G034082P01U q11EdgeS003G034082Y q11EdgeS003G034082P01LogArgument q11EdgeS003G034082P01AtanArgument q11EdgeS003G034082P01LogValue q11EdgeS003G034082P01AtanValue q11EdgeS003G034082P01
    q11EdgeS003G034082P01LogArgument_exact q11EdgeS003G034082P01AtanArgument_exact q11EdgeS003G034082P01LogValue_exact q11EdgeS003G034082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P01U = N3.frac (1254464460340630336727) (653866221742897302500) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (653866221742897302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653866221742897302499 rfl
  have hInt18 : (0 : Int) * 653866221742897302500 ≤ (1254464460340630336727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1254464460340630336727 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P01LogValue.lo = N3.frac (1496990919867) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082P01LogValue.hi = N3.frac (1496990919869) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1496990919867 : Int) * (2199023255552 : Int) = (1496990919867 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) = N3.frac (1496990919867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1496990919869 : Int) * (2199023255552 : Int) = (1496990919869 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) = N3.frac (1496990919869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P01AtanValue.lo = N3.frac (731364811893) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G034082P01AtanValue.hi = N3.frac (365682405947) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1496990919867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-702032335685 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) - (1 : Rat)) = N3.frac (-702032335685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (287573405526510390735269789696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1254464460340630336727 : Int) * (-702032335685 : Int) * (287573405526510390735269789696000 : Int) = (-176134923025351153199524769640599 : Int) * 653866221742897302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) - (1 : Rat))) = N3.frac (-176134923025351153199524769640599) (287573405526510390735269789696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (731364811893 : Int) * (2246667230675862427619295232 : Int) = (1405997477114424967010390625 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.lo) = N3.frac (1405997477114424967010390625) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (287573405526510390735269789696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5425913311820950768589996032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-176134923025351153199524769640599 : Int) * 2246667230675862427619295232 + (1405997477114424967010390625 : Int) * 287573405526510390735269789696000) * (5425913311820950768589996032000 : Int) = (72316114062174388260476044517 : Int) * 287573405526510390735269789696000 * 2246667230675862427619295232 := rfl
  have hBridge57 : ((q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.lo)) = N3.frac (72316114062174388260476044517) (5425913311820950768589996032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1496990919869 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-702032335683 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) - (1 : Rat)) = N3.frac (-702032335683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (653866221742897302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1254464460340630336727 : Int) * (-702032335683 : Int) * (1437867027632551953676348948480000 : Int) = (-880674615124246837076942587529541 : Int) * 653866221742897302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) - (1 : Rat))) = N3.frac (-880674615124246837076942587529541) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (365682405947 : Int) * (1123333615337931213809647616 : Int) = (702998738558173698383359375 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.hi) = N3.frac (702998738558173698383359375) (1123333615337931213809647616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-880674615124246837076942587529541 : Int) * 1123333615337931213809647616 + (702998738558173698383359375 : Int) * 1437867027632551953676348948480000) * (1437867027632551953676348948480000 : Int) = (19163770230215496853757412470459 : Int) * 1437867027632551953676348948480000 * 1123333615337931213809647616 := rfl
  have hBridge77 : ((q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.hi)) = N3.frac (19163770230215496853757412470459) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5425913311820950768589996032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (14654198052 : Int) * 5425913311820950768589996032000 ≤ (72316114062174388260476044517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2528799980393618152718380040192 rfl
  have hInt80 : (72316114062174388260476044517 : Int) * 1099511627776 < ((14654198052 : Int)+1) * 5425913311820950768589996032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2897113331427332615871615991807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.lo))) = N3.frac (14654198052) 1099511627776 := root129_rdn_cert (14654198052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1437867027632551953676348948480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((14654198056 : Int)-1) * 1437867027632551953676348948480000 < (19163770230215496853757412470459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467917110685016346903305397469183 rfl
  have hInt84 : (19163770230215496853757412470459 : Int) * 1099511627776 ≤ (14654198056 : Int) * 1437867027632551953676348948480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 969949916947535606773043551010816 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.hi))) = N3.frac (14654198056) 1099511627776 := root129_rup_cert (14654198056 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P01.g.lo = N3.frac (3663549513) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14654198052 : Int) * 274877906944 = (3663549513 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.lo))) = q11EdgeS003G034082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P01.g.hi = N3.frac (1831774757) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14654198056 : Int) * 137438953472 = (1831774757 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P01AtanValue.hi))) = q11EdgeS003G034082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P01.l.lo = N3.frac (1496990919867) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1496990919867 : Int) * 2199023255552 = (1496990919867 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.lo) = q11EdgeS003G034082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P01.l.hi = N3.frac (1496990919869) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1496990919869 : Int) * 2199023255552 = (1496990919869 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P01LogValue.hi) = q11EdgeS003G034082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P01.a.lo = N3.frac (731364811893) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (731364811893 : Int) * 549755813888 = (731364811893 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G034082P01AtanValue.lo = q11EdgeS003G034082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P01.a.hi = N3.frac (365682405947) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (365682405947 : Int) * 274877906944 = (365682405947 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G034082P01AtanValue.hi = q11EdgeS003G034082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P01_exact : edge (q11EdgeS003G034082X - pinnedEdge 1) q11EdgeS003G034082Y = q11EdgeS003G034082P01 := by
  rw [q11EdgeS003G034082P01U_exact]
  exact q11EdgeS003G034082P01AtU_exact

end Li2Lean.P0.Q11Data
end
