/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082P05U : Rat := ((3801235098700812381373 : Rat) / 2526594714493940322500)
def q11EdgeS003G009082P05LogArgument : Rat := ((14798051631289155959922781052993695197365129 : Rat) / 6383680851308715811963887572191404006250000)
def q11EdgeS003G009082P05AtanArgument : Rat := ((3801235098700812381373 : Rat) / 590477227075000000000)
theorem q11EdgeS003G009082P05U_exact : q11EdgeS003G009082X - pinnedEdge 5 = q11EdgeS003G009082P05U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (28 : Int) * 5053189428987880645000) * (2526594714493940322500 : Int) = (3801235098700812381373 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 5) = N3.frac (3801235098700812381373) (2526594714493940322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P05U = N3.frac (3801235098700812381373) (2526594714493940322500) := rfl
  have hInt9 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3801235098700812381373 : Int) * 2526594714493940322500 = (3801235098700812381373 : Int) * 2526594714493940322500 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 5) = q11EdgeS003G009082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P05LogArgument_exact : q11EdgeS003G009082P05U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P05LogArgument := by
  have hBridge1 : q11EdgeS003G009082P05U = N3.frac (3801235098700812381373) (2526594714493940322500) := rfl
  have hInt2 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3801235098700812381373 : Int) * (3801235098700812381373 : Int) * (6383680851308715811963887572191404006250000 : Int) = (14449388275594974846867156052993695197365129 : Int) * 2526594714493940322500 * 2526594714493940322500 := rfl
  have hBridge6 : (q11EdgeS003G009082P05U * q11EdgeS003G009082P05U) = N3.frac (14449388275594974846867156052993695197365129) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05U ^ 2) = (q11EdgeS003G009082P05U * q11EdgeS003G009082P05U) := pow_two q11EdgeS003G009082P05U
  have hBridge8 : (q11EdgeS003G009082P05U ^ 2) = N3.frac (14449388275594974846867156052993695197365129) (6383680851308715811963887572191404006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14449388275594974846867156052993695197365129 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 6383680851308715811963887572191404006250000) * (6383680851308715811963887572191404006250000 : Int) = (14798051631289155959922781052993695197365129 : Int) * 6383680851308715811963887572191404006250000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P05U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (14798051631289155959922781052993695197365129) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P05LogArgument = N3.frac (14798051631289155959922781052993695197365129) (6383680851308715811963887572191404006250000) := rfl
  have hInt23 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14798051631289155959922781052993695197365129 : Int) * 6383680851308715811963887572191404006250000 = (14798051631289155959922781052993695197365129 : Int) * 6383680851308715811963887572191404006250000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P05U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P05AtanArgument_exact : q11EdgeS003G009082P05U / q11EdgeS003G009082Y = q11EdgeS003G009082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P05U = N3.frac (3801235098700812381373) (2526594714493940322500) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3801235098700812381373 : Int) * 1010637885797576129 * (590477227075000000000 : Int) = (3801235098700812381373 : Int) * 2526594714493940322500 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P05U / q11EdgeS003G009082Y) = N3.frac (3801235098700812381373) (590477227075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P05AtanArgument = N3.frac (3801235098700812381373) (590477227075000000000) := rfl
  have hInt10 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801235098700812381373 : Int) * 590477227075000000000 = (3801235098700812381373 : Int) * 590477227075000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P05U / q11EdgeS003G009082Y) = q11EdgeS003G009082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P05LogK : Int := 1
def q11EdgeS003G009082P05LogDown : Rat := ((1274392487345 : Rat) / 1099511627776)
def q11EdgeS003G009082P05LogUp : Rat := ((637196243673 : Rat) / 549755813888)
def q11EdgeS003G009082P05LogY : Rat := ((174880859569 : Rat) / 2373904115121)
theorem q11EdgeS003G009082P05LogK_exact : logRed q11EdgeS003G009082P05LogArgument = q11EdgeS003G009082P05LogK := by
  have hBridge1 : q11EdgeS003G009082P05LogArgument = N3.frac (14798051631289155959922781052993695197365129) (6383680851308715811963887572191404006250000) := rfl
  have hInt2 : (6383680851308715811963887572191404006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2022439505126830604221035166883161440139031 : Int) * 14798051631289155959922781052993695197365129 + (4688230022008410423778985843502731395258661 : Int) * 6383680851308715811963887572191404006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P05LogArgument.num = (14798051631289155959922781052993695197365129 : Int) ∧ q11EdgeS003G009082P05LogArgument.den = (6383680851308715811963887572191404006250000 : Nat) := N3.canonical hInt2 (-2022439505126830604221035166883161440139031) (4688230022008410423778985843502731395258661) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14798051631289155959922781052993695197365129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14798051631289155959922781052993695197365129 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14798051631289155959922781052993695197365129 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6383680851308715811963887572191404006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6383680851308715811963887572191404006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6383680851308715811963887572191404006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12767361702617431623927775144382808012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14798051631289155959922781052993695197365129 : Int) * 1 * (12767361702617431623927775144382808012500000 : Int) = (14798051631289155959922781052993695197365129 : Int) * 6383680851308715811963887572191404006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P05LogArgument / pow2z (1 : Int)) = N3.frac (14798051631289155959922781052993695197365129) (12767361702617431623927775144382808012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12767361702617431623927775144382808012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12767361702617431623927775144382808012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14798051631289155959922781052993695197365129 : Int) * 3 ≤ (4 : Int) * 12767361702617431623927775144382808012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6675291916602258615942757418550146457904613 rfl
  have hBridge42 : (q11EdgeS003G009082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12767361702617431623927775144382808012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12767361702617431623927775144382808012499999 rfl
  have hInt45 : (2 : Int) * 12767361702617431623927775144382808012500000 ≤ (14798051631289155959922781052993695197365129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18859431488632604631912792870215469567095387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14798051631289155959922781052993695197365129 : Int) - (Nat.log2 6383680851308715811963887572191404006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G009082P05LogDown_exact : rdn (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK) = q11EdgeS003G009082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogArgument = N3.frac (14798051631289155959922781052993695197365129) (6383680851308715811963887572191404006250000) := rfl
  have hInt10 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12767361702617431623927775144382808012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14798051631289155959922781052993695197365129 : Int) * 1 * (12767361702617431623927775144382808012500000 : Int) = (14798051631289155959922781052993695197365129 : Int) * 6383680851308715811963887572191404006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK) = N3.frac (14798051631289155959922781052993695197365129) (12767361702617431623927775144382808012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12767361702617431623927775144382808012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274392487345 : Int) * 12767361702617431623927775144382808012500000 ≤ (14798051631289155959922781052993695197365129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109158659048829960075916414655721197723104 rfl
  have hInt18 : (14798051631289155959922781052993695197365129 : Int) * 1099511627776 < ((1274392487345 : Int)+1) * 12767361702617431623927775144382808012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12658203043568601663851858729727086814776895 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK)) = N3.frac (1274392487345) 1099511627776 := root129_rdn_cert (1274392487345 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P05LogDown = N3.frac (1274392487345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274392487345 : Int) * 1099511627776 = (1274392487345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK)) = q11EdgeS003G009082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P05LogUp_exact : rup (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK) = q11EdgeS003G009082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogArgument = N3.frac (14798051631289155959922781052993695197365129) (6383680851308715811963887572191404006250000) := rfl
  have hInt10 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12767361702617431623927775144382808012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14798051631289155959922781052993695197365129 : Int) * 1 * (12767361702617431623927775144382808012500000 : Int) = (14798051631289155959922781052993695197365129 : Int) * 6383680851308715811963887572191404006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK) = N3.frac (14798051631289155959922781052993695197365129) (12767361702617431623927775144382808012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12767361702617431623927775144382808012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274392487346 : Int)-1) * 12767361702617431623927775144382808012500000 < (14798051631289155959922781052993695197365129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109158659048829960075916414655721197723103 rfl
  have hInt18 : (14798051631289155959922781052993695197365129 : Int) * 1099511627776 ≤ (1274392487346 : Int) * 12767361702617431623927775144382808012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12658203043568601663851858729727086814776896 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK)) = N3.frac (1274392487346) 1099511627776 := root129_rup_cert (1274392487346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P05LogUp = N3.frac (637196243673) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274392487346 : Int) * 549755813888 = (637196243673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P05LogArgument / pow2z q11EdgeS003G009082P05LogK)) = q11EdgeS003G009082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P05LogY_exact : logCoordinate q11EdgeS003G009082P05LogDown = q11EdgeS003G009082P05LogY := by
  have hBridge1 : q11EdgeS003G009082P05LogDown = N3.frac (1274392487345) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274392487345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (174880859569 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P05LogDown - (1 : Rat)) = N3.frac (174880859569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274392487345 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2373904115121 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P05LogDown + (1 : Rat)) = N3.frac (2373904115121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174880859569 : Int) * 1099511627776 * (2373904115121 : Int) = (174880859569 : Int) * 1099511627776 * (2373904115121 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P05LogDown - (1 : Rat)) / (q11EdgeS003G009082P05LogDown + (1 : Rat))) = N3.frac (174880859569) (2373904115121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P05LogDown = ((q11EdgeS003G009082P05LogDown - (1 : Rat)) / (q11EdgeS003G009082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P05LogDown = N3.frac (174880859569) (2373904115121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt23 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174880859569 : Int) * 2373904115121 = (174880859569 : Int) * 2373904115121 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P05LogDown = q11EdgeS003G009082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P05LogH0 : Rat := ((104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452 : Rat) / 104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685)
def q11EdgeS003G009082P05LogH1 : Rat := ((6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047 : Rat) / 18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285)
def q11EdgeS003G009082P05LogH2 : Rat := ((658776093996284624246645362039559353193142700481917406350960859934807377632 : Rat) / 3281107613030983120421712328736537307912330997484350855051147219816037889885)
def q11EdgeS003G009082P05LogH3 : Rat := ((16705653958354814458798626642942315012661688346971 : Rat) / 116445879016881966029774045515062860824708547535897)
def q11EdgeS003G009082P05LogH4 : Rat := ((2306106594854256626632700 : Rat) / 20663209408557532743097017)
def q11EdgeS003G009082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P05LogP1 : Rat := ((30583315043592298865761 : Rat) / 5635420747788418020844641)
def q11EdgeS003G009082P05LogP2 : Rat := ((935339159055619017471711275831827767098109121 : Rat) / 31757967004604172553574739685926234770375058418881)
def q11EdgeS003G009082P05LogP3 : Rat := ((28605772174006683093729958005062496318255566935370522509776108706081 : Rat) / 178969506165326352023002490658356580431581690771873683002789848353602066721)
def q11EdgeS003G009082P05LogP4 : Rat := ((874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641 : Rat) / 1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161)
def q11EdgeS003G009082P05LogP5 : Rat := ((26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801 : Rat) / 5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201)
def q11EdgeS003G009082P05LogP6 : Rat := ((818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561 : Rat) / 32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841)
theorem q11EdgeS003G009082P05LogH6_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 6 0 = q11EdgeS003G009082P05LogH6 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P05LogH5_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 5 1 = q11EdgeS003G009082P05LogH5 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30583315043592298865761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5635420747788418020844641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH6)) = q11EdgeS003G009082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 5 0 q11EdgeS003G009082P05LogH6 q11EdgeS003G009082P05LogH5 q11EdgeS003G009082P05LogH6_exact hBridge32
theorem q11EdgeS003G009082P05LogH4_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 4 2 = q11EdgeS003G009082P05LogH4 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH4 = N3.frac (2306106594854256626632700) (20663209408557532743097017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61989628225672598229291051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30583315043592298865761 : Int) * (1 : Int) * (61989628225672598229291051 : Int) = (30583315043592298865761 : Int) * 5635420747788418020844641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH5) = N3.frac (30583315043592298865761) (61989628225672598229291051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61989628225672598229291051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20663209408557532743097017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61989628225672598229291051 + (30583315043592298865761 : Int) * 9) * (20663209408557532743097017 : Int) = (2306106594854256626632700 : Int) * 9 * 61989628225672598229291051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH5)) = N3.frac (2306106594854256626632700) (20663209408557532743097017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20663209408557532743097017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20663209408557532743097017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2306106594854256626632700 : Int) * 20663209408557532743097017 = (2306106594854256626632700 : Int) * 20663209408557532743097017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH5)) = q11EdgeS003G009082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 4 1 q11EdgeS003G009082P05LogH5 q11EdgeS003G009082P05LogH4 q11EdgeS003G009082P05LogH5_exact hBridge32
theorem q11EdgeS003G009082P05LogH3_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 3 3 = q11EdgeS003G009082P05LogH3 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH3 = N3.frac (16705653958354814458798626642942315012661688346971) (116445879016881966029774045515062860824708547535897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P05LogH4 = N3.frac (2306106594854256626632700) (20663209408557532743097017) := rfl
  have hInt19 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20663209408557532743097017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116445879016881966029774045515062860824708547535897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30583315043592298865761 : Int) * (2306106594854256626632700 : Int) * (116445879016881966029774045515062860824708547535897 : Int) = (70528384514533597402334426504763466274752984700 : Int) * 5635420747788418020844641 * 20663209408557532743097017 := rfl
  have hBridge23 : ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH4) = N3.frac (70528384514533597402334426504763466274752984700) (116445879016881966029774045515062860824708547535897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116445879016881966029774045515062860824708547535897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116445879016881966029774045515062860824708547535897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116445879016881966029774045515062860824708547535897 + (70528384514533597402334426504763466274752984700 : Int) * 7) * (116445879016881966029774045515062860824708547535897 : Int) = (16705653958354814458798626642942315012661688346971 : Int) * 7 * 116445879016881966029774045515062860824708547535897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH4)) = N3.frac (16705653958354814458798626642942315012661688346971) (116445879016881966029774045515062860824708547535897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116445879016881966029774045515062860824708547535897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116445879016881966029774045515062860824708547535897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16705653958354814458798626642942315012661688346971 : Int) * 116445879016881966029774045515062860824708547535897 = (16705653958354814458798626642942315012661688346971 : Int) * 116445879016881966029774045515062860824708547535897 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH4)) = q11EdgeS003G009082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 3 2 q11EdgeS003G009082P05LogH4 q11EdgeS003G009082P05LogH3 q11EdgeS003G009082P05LogH4_exact hBridge32
theorem q11EdgeS003G009082P05LogH2_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 2 4 = q11EdgeS003G009082P05LogH2 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH2 = N3.frac (658776093996284624246645362039559353193142700481917406350960859934807377632) (3281107613030983120421712328736537307912330997484350855051147219816037889885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P05LogH3 = N3.frac (16705653958354814458798626642942315012661688346971) (116445879016881966029774045515062860824708547535897) := rfl
  have hInt19 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116445879016881966029774045515062860824708547535897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (656221522606196624084342465747307461582466199496870171010229443963207577977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30583315043592298865761 : Int) * (16705653958354814458798626642942315012661688346971 : Int) * (656221522606196624084342465747307461582466199496870171010229443963207577977 : Int) = (510914278017600032460579258450378322135300197009447068146283194319959931 : Int) * 5635420747788418020844641 * 116445879016881966029774045515062860824708547535897 := rfl
  have hBridge23 : ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH3) = N3.frac (510914278017600032460579258450378322135300197009447068146283194319959931) (656221522606196624084342465747307461582466199496870171010229443963207577977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (656221522606196624084342465747307461582466199496870171010229443963207577977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3281107613030983120421712328736537307912330997484350855051147219816037889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 656221522606196624084342465747307461582466199496870171010229443963207577977 + (510914278017600032460579258450378322135300197009447068146283194319959931 : Int) * 5) * (3281107613030983120421712328736537307912330997484350855051147219816037889885 : Int) = (658776093996284624246645362039559353193142700481917406350960859934807377632 : Int) * 5 * 656221522606196624084342465747307461582466199496870171010229443963207577977 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH3)) = N3.frac (658776093996284624246645362039559353193142700481917406350960859934807377632) (3281107613030983120421712328736537307912330997484350855051147219816037889885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3281107613030983120421712328736537307912330997484350855051147219816037889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3281107613030983120421712328736537307912330997484350855051147219816037889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (658776093996284624246645362039559353193142700481917406350960859934807377632 : Int) * 3281107613030983120421712328736537307912330997484350855051147219816037889885 = (658776093996284624246645362039559353193142700481917406350960859934807377632 : Int) * 3281107613030983120421712328736537307912330997484350855051147219816037889885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH3)) = q11EdgeS003G009082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 2 3 q11EdgeS003G009082P05LogH3 q11EdgeS003G009082P05LogH2 q11EdgeS003G009082P05LogH3_exact hBridge32
theorem q11EdgeS003G009082P05LogH1_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 1 5 = q11EdgeS003G009082P05LogH1 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH1 = N3.frac (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047) (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P05LogH2 = N3.frac (658776093996284624246645362039559353193142700481917406350960859934807377632) (3281107613030983120421712328736537307912330997484350855051147219816037889885) := rfl
  have hInt19 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3281107613030983120421712328736537307912330997484350855051147219816037889885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30583315043592298865761 : Int) * (658776093996284624246645362039559353193142700481917406350960859934807377632 : Int) * (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) = (20147556825875545868096492947840048854648433446602805178195341233020567526872018916351448402057952 : Int) * 5635420747788418020844641 * 3281107613030983120421712328736537307912330997484350855051147219816037889885 := rfl
  have hBridge23 : ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH2) = N3.frac (20147556825875545868096492947840048854648433446602805178195341233020567526872018916351448402057952) (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 + (20147556825875545868096492947840048854648433446602805178195341233020567526872018916351448402057952 : Int) * 3) * (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) = (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047 : Int) * 3 * 18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH2)) = N3.frac (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047) (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047 : Int) * 18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 = (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047 : Int) * 18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH2)) = q11EdgeS003G009082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 1 4 q11EdgeS003G009082P05LogH2 q11EdgeS003G009082P05LogH1 q11EdgeS003G009082P05LogH2_exact hBridge32
theorem q11EdgeS003G009082P05LogH0_exact : hsum (q11EdgeS003G009082P05LogY ^ 2) 0 6 = q11EdgeS003G009082P05LogH0 := by
  have hBridge1 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt2 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge6 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge8 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P05LogH0 = N3.frac (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452) (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P05LogH1 = N3.frac (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047) (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285) := rfl
  have hInt19 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30583315043592298865761 : Int) * (6183621529559653612893259483768499133853596009903683992943542286857547743637922632374934044085510047 : Int) * (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) = (189115645348862975523321204291944277247715491836214911476205610023232892730307652413521125545635149410741769392333269800767 : Int) * 5635420747788418020844641 * 18490421918201334201075488972461977254996842729371243563296040836873581528333151840375747787050356285 := rfl
  have hBridge23 : ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH1) = N3.frac (189115645348862975523321204291944277247715491836214911476205610023232892730307652413521125545635149410741769392333269800767) (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 + (189115645348862975523321204291944277247715491836214911476205610023232892730307652413521125545635149410741769392333269800767 : Int) * 1) * (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) = (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452 : Int) * 1 * 104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH1)) = N3.frac (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452) (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452 : Int) * 104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 = (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452 : Int) * 104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P05LogY ^ 2) * q11EdgeS003G009082P05LogH1)) = q11EdgeS003G009082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 0 5 q11EdgeS003G009082P05LogH1 q11EdgeS003G009082P05LogH0 q11EdgeS003G009082P05LogH1_exact hBridge32
theorem q11EdgeS003G009082P05LogP0_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P05LogP0 := by
  have hBridge1 : q11EdgeS003G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P05LogP1_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P05LogP1 := by
  have hBridge1 : q11EdgeS003G009082P05LogP1 = N3.frac (30583315043592298865761) (5635420747788418020844641) := rfl
  have hBridge2 : q11EdgeS003G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt4 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge8 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge10 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30583315043592298865761 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 1 * 5635420747788418020844641 := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogP0 * (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30583315043592298865761 : Int) * 5635420747788418020844641 = (30583315043592298865761 : Int) * 5635420747788418020844641 := rfl
  have hBridge19 : (q11EdgeS003G009082P05LogP0 * (q11EdgeS003G009082P05LogY ^ 2)) = q11EdgeS003G009082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 0 q11EdgeS003G009082P05LogP0 q11EdgeS003G009082P05LogP1 q11EdgeS003G009082P05LogP0_exact hBridge19
theorem q11EdgeS003G009082P05LogP2_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P05LogP2 := by
  have hBridge1 : q11EdgeS003G009082P05LogP2 = N3.frac (935339159055619017471711275831827767098109121) (31757967004604172553574739685926234770375058418881) := rfl
  have hBridge2 : q11EdgeS003G009082P05LogP1 = N3.frac (30583315043592298865761) (5635420747788418020844641) := rfl
  have hBridge3 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt4 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge8 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge10 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge9.trans hBridge8
  have hInt11 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31757967004604172553574739685926234770375058418881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30583315043592298865761 : Int) * (30583315043592298865761 : Int) * (31757967004604172553574739685926234770375058418881 : Int) = (935339159055619017471711275831827767098109121 : Int) * 5635420747788418020844641 * 5635420747788418020844641 := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogP1 * (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (935339159055619017471711275831827767098109121) (31757967004604172553574739685926234770375058418881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31757967004604172553574739685926234770375058418881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31757967004604172553574739685926234770375058418881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (935339159055619017471711275831827767098109121 : Int) * 31757967004604172553574739685926234770375058418881 = (935339159055619017471711275831827767098109121 : Int) * 31757967004604172553574739685926234770375058418881 := rfl
  have hBridge19 : (q11EdgeS003G009082P05LogP1 * (q11EdgeS003G009082P05LogY ^ 2)) = q11EdgeS003G009082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 1 q11EdgeS003G009082P05LogP1 q11EdgeS003G009082P05LogP2 q11EdgeS003G009082P05LogP1_exact hBridge19
theorem q11EdgeS003G009082P05LogP3_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P05LogP3 := by
  have hBridge1 : q11EdgeS003G009082P05LogP3 = N3.frac (28605772174006683093729958005062496318255566935370522509776108706081) (178969506165326352023002490658356580431581690771873683002789848353602066721) := rfl
  have hBridge2 : q11EdgeS003G009082P05LogP2 = N3.frac (935339159055619017471711275831827767098109121) (31757967004604172553574739685926234770375058418881) := rfl
  have hBridge3 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt4 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge8 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge10 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge9.trans hBridge8
  have hInt11 : (31757967004604172553574739685926234770375058418881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178969506165326352023002490658356580431581690771873683002789848353602066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (935339159055619017471711275831827767098109121 : Int) * (30583315043592298865761 : Int) * (178969506165326352023002490658356580431581690771873683002789848353602066721 : Int) = (28605772174006683093729958005062496318255566935370522509776108706081 : Int) * 31757967004604172553574739685926234770375058418881 * 5635420747788418020844641 := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogP2 * (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (28605772174006683093729958005062496318255566935370522509776108706081) (178969506165326352023002490658356580431581690771873683002789848353602066721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178969506165326352023002490658356580431581690771873683002789848353602066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178969506165326352023002490658356580431581690771873683002789848353602066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28605772174006683093729958005062496318255566935370522509776108706081 : Int) * 178969506165326352023002490658356580431581690771873683002789848353602066721 = (28605772174006683093729958005062496318255566935370522509776108706081 : Int) * 178969506165326352023002490658356580431581690771873683002789848353602066721 := rfl
  have hBridge19 : (q11EdgeS003G009082P05LogP2 * (q11EdgeS003G009082P05LogY ^ 2)) = q11EdgeS003G009082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 2 q11EdgeS003G009082P05LogP2 q11EdgeS003G009082P05LogP3 q11EdgeS003G009082P05LogP2_exact hBridge19
theorem q11EdgeS003G009082P05LogP4_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P05LogP4 := by
  have hBridge1 : q11EdgeS003G009082P05LogP4 = N3.frac (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641) (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161) := rfl
  have hBridge2 : q11EdgeS003G009082P05LogP3 = N3.frac (28605772174006683093729958005062496318255566935370522509776108706081) (178969506165326352023002490658356580431581690771873683002789848353602066721) := rfl
  have hBridge3 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt4 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge8 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge10 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge9.trans hBridge8
  have hInt11 : (178969506165326352023002490658356580431581690771873683002789848353602066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28605772174006683093729958005062496318255566935370522509776108706081 : Int) * (30583315043592298865761 : Int) * (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 : Int) = (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641 : Int) * 178969506165326352023002490658356580431581690771873683002789848353602066721 * 5635420747788418020844641 := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogP3 * (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641) (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641 : Int) * 1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 = (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641 : Int) * 1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 := rfl
  have hBridge19 : (q11EdgeS003G009082P05LogP3 * (q11EdgeS003G009082P05LogY ^ 2)) = q11EdgeS003G009082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 3 q11EdgeS003G009082P05LogP3 q11EdgeS003G009082P05LogP4 q11EdgeS003G009082P05LogP3_exact hBridge19
theorem q11EdgeS003G009082P05LogP5_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P05LogP5 := by
  have hBridge1 : q11EdgeS003G009082P05LogP5 = N3.frac (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801) (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201) := rfl
  have hBridge2 : q11EdgeS003G009082P05LogP4 = N3.frac (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641) (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161) := rfl
  have hBridge3 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt4 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge8 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge10 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge9.trans hBridge8
  have hInt11 : (1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (874859342462872571055886937159236142382462274638232720625949755227504621097151013623392641 : Int) * (30583315043592298865761 : Int) * (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 : Int) = (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801 : Int) * 1008568468265527320058663034861562395727100512511158739816147682011286265181808282202313515657292161 * 5635420747788418020844641 := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogP4 * (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801) (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801 : Int) * 5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 = (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801 : Int) * 5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 := rfl
  have hBridge19 : (q11EdgeS003G009082P05LogP4 * (q11EdgeS003G009082P05LogY ^ 2)) = q11EdgeS003G009082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 4 q11EdgeS003G009082P05LogP4 q11EdgeS003G009082P05LogP5 q11EdgeS003G009082P05LogP4_exact hBridge19
theorem q11EdgeS003G009082P05LogP6_exact : (q11EdgeS003G009082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P05LogP6 := by
  have hBridge1 : q11EdgeS003G009082P05LogP6 = N3.frac (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561) (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841) := rfl
  have hBridge2 : q11EdgeS003G009082P05LogP5 = N3.frac (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801) (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201) := rfl
  have hBridge3 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hInt4 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge8 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge10 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge9.trans hBridge8
  have hInt11 : (5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26756098889372037567606767047019542110736120193901749653181022842243817195717140326977230710948465483081054264801 : Int) * (30583315043592298865761 : Int) * (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 : Int) = (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561 : Int) * 5683707671628737319990117087281653652649939580933839001274660518361841255597684849628879505716590576661269841315432128159201 * 5635420747788418020844641 := rfl
  have hBridge15 : (q11EdgeS003G009082P05LogP5 * (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561) (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561 : Int) * 32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 = (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561 : Int) * 32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 := rfl
  have hBridge19 : (q11EdgeS003G009082P05LogP5 * (q11EdgeS003G009082P05LogY ^ 2)) = q11EdgeS003G009082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05LogY ^ 2) 5 q11EdgeS003G009082P05LogP5 q11EdgeS003G009082P05LogP6 q11EdgeS003G009082P05LogP5_exact hBridge19
def q11EdgeS003G009082P05LogPositive : QI := ⟨((231103781307 : Rat) / 274877906944), ((462207562615 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082P05LogPositive_exact : logPos q11EdgeS003G009082P05LogArgument q11EdgeS003G009082P05LogK = q11EdgeS003G009082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P05LogArgument q11EdgeS003G009082P05LogK q11EdgeS003G009082P05LogDown q11EdgeS003G009082P05LogUp q11EdgeS003G009082P05LogY q11EdgeS003G009082P05LogH0 q11EdgeS003G009082P05LogP6 q11EdgeS003G009082P05LogPositive
    q11EdgeS003G009082P05LogDown_exact q11EdgeS003G009082P05LogUp_exact q11EdgeS003G009082P05LogY_exact q11EdgeS003G009082P05LogH0_exact q11EdgeS003G009082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P05LogDown = N3.frac (1274392487345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P05LogUp = N3.frac (637196243673) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082P05LogY = N3.frac (174880859569) (2373904115121) := rfl
  have hBridge7 : q11EdgeS003G009082P05LogH0 = N3.frac (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452) (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685) := rfl
  have hBridge8 : q11EdgeS003G009082P05LogP6 = N3.frac (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561) (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274392487345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274392487344 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2373904115121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373904115120 rfl
  have hInt15 : (0 : Int) * 2373904115121 ≤ (174880859569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174880859569 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G009082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174880859569 : Int) * (104390422958542380508675467804455594575829941142289929934844981779990322578687863228942978730349795721534022193508588952719452 : Int) * (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) = (18255886897761363554672637271306379587512114058530340684018474578450851257062522161625455959650856543825428364478704888035875265866636188 : Int) * 2373904115121 * 104201307313193517533152146600163650298582225650453715023368776169967089685957555576529457604804160572123280424116255682918685 := rfl
  have hBridge21 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0) = N3.frac (18255886897761363554672637271306379587512114058530340684018474578450851257062522161625455959650856543825428364478704888035875265866636188) (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18255886897761363554672637271306379587512114058530340684018474578450851257062522161625455959650856543825428364478704888035875265866636188 : Int) * (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) = (36511773795522727109345274542612759175024228117060681368036949156901702514125044323250911919301713087650856728957409776071750531733272376 : Int) * 1 * 247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) = N3.frac (36511773795522727109345274542612759175024228117060681368036949156901702514125044323250911919301713087650856728957409776071750531733272376) (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76036348540640466748907549639696702669370579618297522256123650924896666380565709825564920315342359053669916548299303751774304791376403224180789072744588644427761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174880859569 : Int) * (818290201671175036389313377806552420027465782677402036883772982401974445270588938296222968683286875626246660635140096078112724046378561 : Int) * (76036348540640466748907549639696702669370579618297522256123650924896666380565709825564920315342359053669916548299303751774304791376403224180789072744588644427761 : Int) = (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * 2373904115121 * 32030084137060787128010515453025123678828342084557738282488366044521378694850370147948467382576062681612653493304287346536103048309318405362535691841 := rfl
  have hBridge31 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) = N3.frac (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209) (76036348540640466748907549639696702669370579618297522256123650924896666380565709825564920315342359053669916548299303751774304791376403224180789072744588644427761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2373904115121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (174880859569 : Int) * (174880859569 : Int) * (5635420747788418020844641 : Int) = (30583315043592298865761 : Int) * 2373904115121 * 2373904115121 := rfl
  have hBridge36 : (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) = N3.frac (30583315043592298865761) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G009082P05LogY ^ 2) = (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogY) := pow_two q11EdgeS003G009082P05LogY
  have hBridge38 : (q11EdgeS003G009082P05LogY ^ 2) = N3.frac (30583315043592298865761) (5635420747788418020844641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5635420747788418020844641 - (30583315043592298865761 : Int) * 1) * (5635420747788418020844641 : Int) = (5604837432744825721978880 : Int) * 1 * 5635420747788418020844641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2)) = N3.frac (5604837432744825721978880) (5635420747788418020844641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76036348540640466748907549639696702669370579618297522256123650924896666380565709825564920315342359053669916548299303751774304791376403224180789072744588644427761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5635420747788418020844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75623700806556831339960969089995611867156303119664516613623893348665554042877125197222158635251880731379672987023692392550643466859391183353271076453083491860480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5604837432744825721978880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * 5635420747788418020844641 * (75623700806556831339960969089995611867156303119664516613623893348665554042877125197222158635251880731379672987023692392550643466859391183353271076453083491860480 : Int) = (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * 76036348540640466748907549639696702669370579618297522256123650924896666380565709825564920315342359053669916548299303751774304791376403224180789072744588644427761 * (5604837432744825721978880 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))) = N3.frac (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209) (75623700806556831339960969089995611867156303119664516613623893348665554042877125197222158635251880731379672987023692392550643466859391183353271076453083491860480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75623700806556831339960969089995611867156303119664516613623893348665554042877125197222158635251880731379672987023692392550643466859391183353271076453083491860480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * (37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 : Int) = (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * 1 * 75623700806556831339960969089995611867156303119664516613623893348665554042877125197222158635251880731379672987023692392550643466859391183353271076453083491860480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2)))) = N3.frac (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209) (37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G009082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G009082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G009082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637196243673 : Int) * 1099511627776 - (1274392487345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G009082P05LogUp - q11EdgeS003G009082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274392487345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274392487345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274392487345 : Int) = (1 : Int) * 1099511627776 * (1274392487345 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G009082P05LogUp - q11EdgeS003G009082P05LogDown) / q11EdgeS003G009082P05LogDown) = N3.frac (1) (1274392487345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((36511773795522727109345274542612759175024228117060681368036949156901702514125044323250911919301713087650856728957409776071750531733272376 : Int) * 37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 - (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * 247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885) * (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 : Int) = (12278553390303129363983099801577659086464257405064056208117602918096102554565330423409269662372461709738863108887164691095949618759212565601584979265946568304673 : Int) * 247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 * 37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) = N3.frac (12278553390303129363983099801577659086464257405064056208117602918096102554565330423409269662372461709738863108887164691095949618759212565601584979265946568304673) (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G009082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12278553390303129363983099801577659086464257405064056208117602918096102554565330423409269662372461709738863108887164691095949618759212565601584979265946568304673 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528) * (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 : Int) = (33349391883675685898990788777165187087797364488166124936990946981699810722341543577630197969379763623595946699639562101799897273323241737588844570284536258333702316569302750613 : Int) * 83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogK : Rat) * L2.lo)) = N3.frac (33349391883675685898990788777165187087797364488166124936990946981699810722341543577630197969379763623595946699639562101799897273323241737588844570284536258333702316569302750613) (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (415930354436062572369785329994975865269359667158154841374931413417660547235824188584721872493885344022588201428630308159028539067726651508442990920491959205232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((36511773795522727109345274542612759175024228117060681368036949156901702514125044323250911919301713087650856728957409776071750531733272376 : Int) * 37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 + (143103293845145450654017977636520735014860346663359418442025661310316001271692540324106575109414176933734411189089135488877598948506778569253300209 : Int) * 247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885) * (415930354436062572369785329994975865269359667158154841374931413417660547235824188584721872493885344022588201428630308159028539067726651508442990920491959205232640 : Int) = (61392766951518795092380092207802683827829290481490607968214608497686237337375479069074325547749438893346722656328365612525908054776818135184792045458256414127963 : Int) * 247363912231778043248170945356723158855845125823599075014717358430226435536634716750465341051522704921465513115335441535390868469521935885 * 37811850403278415669980484544997805933578151559832258306811946674332777021438562598611079317625940365689836493511846196275321733429695591676635538226541745930240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) = N3.frac (61392766951518795092380092207802683827829290481490607968214608497686237337375479069074325547749438893346722656328365612525908054776818135184792045458256414127963) (415930354436062572369785329994975865269359667158154841374931413417660547235824188584721872493885344022588201428630308159028539067726651508442990920491959205232640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (415930354436062572369785329994975865269359667158154841374931413417660547235824188584721872493885344022588201428630308159028539067726651508442990920491959205232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274392487345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((61392766951518795092380092207802683827829290481490607968214608497686237337375479069074325547749438893346722656328365612525908054776818135184792045458256414127963 : Int) * 1274392487345 + (1 : Int) * 415930354436062572369785329994975865269359667158154841374931413417660547235824188584721872493885344022588201428630308159028539067726651508442990920491959205232640) * (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 : Int) = (12278553390369034097945858891158904580557189159349078450609272327922265022816899278836581486228787820352151905210862659921715102511565537717757699708320496539615 : Int) * 415930354436062572369785329994975865269359667158154841374931413417660547235824188584721872493885344022588201428630308159028539067726651508442990920491959205232640 * 1274392487345 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogUp - q11EdgeS003G009082P05LogDown) / q11EdgeS003G009082P05LogDown)) = N3.frac (12278553390369034097945858891158904580557189159349078450609272327922265022816899278836581486228787820352151905210862659921715102511565537717757699708320496539615) (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G009082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12278553390369034097945858891158904580557189159349078450609272327922265022816899278836581486228787820352151905210862659921715102511565537717757699708320496539615 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528) * (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 : Int) = (33349391883707111725085390008009903163964894939122477845862378972923047491315158813011726791946506972828731529171458234092779774943572087390851495989453812491260089293501278827 : Int) * 83186070887212514473957065998995173053871933431630968274986282683532109447164837716944374498777068804517640285726061631805707813545330301688598184098391841046528 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogUp - q11EdgeS003G009082P05LogDown) / q11EdgeS003G009082P05LogDown)) + ((q11EdgeS003G009082P05LogK : Rat) * L2.hi)) = N3.frac (33349391883707111725085390008009903163964894939122477845862378972923047491315158813011726791946506972828731529171458234092779774943572087390851495989453812491260089293501278827) (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (924415125228 : Int) * 39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 ≤ (33349391883675685898990788777165187087797364488166124936990946981699810722341543577630197969379763623595946699639562101799897273323241737588844570284536258333702316569302750613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35115847871488739553182663536903269671388099211443623291951699980024000162672207864382755459504660982156004626777186140976397455515365086472476677508421699736123239853811826688 rfl
  have hInt114 : (33349391883675685898990788777165187087797364488166124936990946981699810722341543577630197969379763623595946699639562101799897273323241737588844570284536258333702316569302750613 : Int) * 1099511627776 < ((924415125228 : Int)+1) * 39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4550361772453385039577930830598548534384268948628211403380961974632652977951284241551566181834197052224736628852382737104784935434518518382392299131512764263876760146188173311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogK : Rat) * L2.lo))) = N3.frac (924415125228) 1099511627776 := root129_rdn_cert (924415125228 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((924415125230 : Int)-1) * 39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 < (33349391883707111725085390008009903163964894939122477845862378972923047491315158813011726791946506972828731529171458234092779774943572087390851495989453812491260089293501278827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30002699431027111252108981564918457274682653812912568370561043275001887271906859862269096136327091611949055900253495798571595510225595675057003920521470296480700901412413898751 rfl
  have hInt118 : (33349391883707111725085390008009903163964894939122477845862378972923047491315158813011726791946506972828731529171458234092779774943572087390851495989453812491260089293501278827 : Int) * 1099511627776 ≤ (924415125230 : Int) * 39666209643942124592760594367501818205772368160071834695332661954656653140623492105934321641338858034380741255629568878081182390949883604854868976639934464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9663510212915013340651612802583360931089714347159266324771618679654765868716632243665225505011766422431685355376073079509586880724287929797865056118464167519299098587586101248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogUp - q11EdgeS003G009082P05LogDown) / q11EdgeS003G009082P05LogDown)) + ((q11EdgeS003G009082P05LogK : Rat) * L2.hi))) = N3.frac (924415125230) 1099511627776 := root129_rup_cert (924415125230 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G009082P05LogPositive.lo = N3.frac (231103781307) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G009082P05LogPositive.hi = N3.frac (462207562615) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (924415125228 : Int) * 274877906944 = (231103781307 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogK : Rat) * L2.lo))) = q11EdgeS003G009082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (924415125230 : Int) * 549755813888 = (462207562615 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P05LogY * q11EdgeS003G009082P05LogP6) / ((1 : Rat) - (q11EdgeS003G009082P05LogY ^ 2))))) + ((q11EdgeS003G009082P05LogUp - q11EdgeS003G009082P05LogDown) / q11EdgeS003G009082P05LogDown)) + ((q11EdgeS003G009082P05LogK : Rat) * L2.hi))) = q11EdgeS003G009082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G009082P05LogValue : QI := ⟨((231103781307 : Rat) / 274877906944), ((462207562615 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082P05LogValue_exact : logI q11EdgeS003G009082P05LogArgument = q11EdgeS003G009082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P05LogArgument q11EdgeS003G009082P05LogK q11EdgeS003G009082P05LogPositive q11EdgeS003G009082P05LogValue q11EdgeS003G009082P05LogK_exact q11EdgeS003G009082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P05LogArgument = N3.frac (14798051631289155959922781052993695197365129) (6383680851308715811963887572191404006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6383680851308715811963887572191404006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6383680851308715811963887572191404006249999 rfl
  have hInt7 : (0 : Int) * 6383680851308715811963887572191404006250000 < (14798051631289155959922781052993695197365129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14798051631289155959922781052993695197365128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P05LogPositive.lo = N3.frac (231103781307) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G009082P05LogPositive.hi = N3.frac (462207562615) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G009082P05LogValue.lo = N3.frac (231103781307) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G009082P05LogValue.hi = N3.frac (462207562615) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (231103781307 : Int) * 274877906944 = (231103781307 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G009082P05LogPositive.lo = q11EdgeS003G009082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (462207562615 : Int) * 549755813888 = (462207562615 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G009082P05LogPositive.hi = q11EdgeS003G009082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P05AtanMagnitude : Rat := ((3801235098700812381373 : Rat) / 590477227075000000000)
def q11EdgeS003G009082P05AtanReduced : Rat := ((590477227075000000000 : Rat) / 3801235098700812381373)
def q11EdgeS003G009082P05AtanRatio : Rat := ((-1439326190400812381373 : Rat) / 15795417621878249525492)
def q11EdgeS003G009082P05AtanDown : Rat := ((-25047705613 : Rat) / 274877906944)
def q11EdgeS003G009082P05AtanUp : Rat := ((-100190822451 : Rat) / 1099511627776)
def q11EdgeS003G009082P05AtanIndex : Nat := 1
theorem q11EdgeS003G009082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P05AtanArgument = q11EdgeS003G009082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P05AtanArgument = N3.frac (3801235098700812381373) (590477227075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt5 : (0 : Int) * 590477227075000000000 ≤ (3801235098700812381373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3801235098700812381373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P05AtanMagnitude = N3.frac (3801235098700812381373) (590477227075000000000) := rfl
  have hInt8 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3801235098700812381373 : Int) * 590477227075000000000 = (3801235098700812381373 : Int) * 590477227075000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P05AtanArgument = q11EdgeS003G009082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P05AtanMagnitude = q11EdgeS003G009082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P05AtanMagnitude = N3.frac (3801235098700812381373) (590477227075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt5 : (1 : Int) * 590477227075000000000 < (3801235098700812381373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3210757871625812381372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 590477227075000000000 * (3801235098700812381373 : Int) = (590477227075000000000 : Int) * 1 * (3801235098700812381373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P05AtanMagnitude) = N3.frac (590477227075000000000) (3801235098700812381373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P05AtanReduced = N3.frac (590477227075000000000) (3801235098700812381373) := rfl
  have hInt14 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (590477227075000000000 : Int) * 3801235098700812381373 = (590477227075000000000 : Int) * 3801235098700812381373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P05AtanMagnitude) = q11EdgeS003G009082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P05AtanIndex_exact : atIdx q11EdgeS003G009082P05AtanReduced = q11EdgeS003G009082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P05AtanReduced = N3.frac (590477227075000000000) (3801235098700812381373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3801235098700812381373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3801235098700812381372 rfl
  have hInt12 : (1 : Int) * 3801235098700812381373 ≤ (590477227075000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 922582717899187618627 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3801235098700812381373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3801235098700812381372 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (590477227075000000000 : Int) * 8 < (3 : Int) * 3801235098700812381373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679887479502437144118 rfl
  have hBridge25 : q11EdgeS003G009082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G009082P05AtanIndex]
theorem q11EdgeS003G009082P05AtanRatio_exact : (q11EdgeS003G009082P05AtanReduced - (q11EdgeS003G009082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P05AtanReduced * ((q11EdgeS003G009082P05AtanIndex : Rat) / 4)) = q11EdgeS003G009082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P05AtanReduced = N3.frac (590477227075000000000) (3801235098700812381373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G009082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G009082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15204940394803249525492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((590477227075000000000 : Int) * 4 - (1 : Int) * 3801235098700812381373) * (15204940394803249525492 : Int) = (-1439326190400812381373 : Int) * 3801235098700812381373 * 4 := rfl
  have hBridge16 : (q11EdgeS003G009082P05AtanReduced - ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1439326190400812381373) (15204940394803249525492) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (590477227075000000000 : Int) * (1 : Int) * (3801235098700812381373 : Int) = (147619306768750000000 : Int) * 3801235098700812381373 * 4 := rfl
  have hBridge22 : (q11EdgeS003G009082P05AtanReduced * ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (147619306768750000000) (3801235098700812381373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3801235098700812381373 + (147619306768750000000 : Int) * 1) * (3801235098700812381373 : Int) = (3948854405469562381373 : Int) * 1 * 3801235098700812381373 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P05AtanReduced * ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3948854405469562381373) (3801235098700812381373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15204940394803249525492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3801235098700812381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15795417621878249525492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3948854405469562381373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1439326190400812381373 : Int) * 3801235098700812381373 * (15795417621878249525492 : Int) = (-1439326190400812381373 : Int) * 15204940394803249525492 * (3948854405469562381373 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P05AtanReduced - ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P05AtanReduced * ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1439326190400812381373) (15795417621878249525492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P05AtanRatio = N3.frac (-1439326190400812381373) (15795417621878249525492) := rfl
  have hInt35 : (15795417621878249525492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15795417621878249525492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1439326190400812381373 : Int) * 15795417621878249525492 = (-1439326190400812381373 : Int) * 15795417621878249525492 := rfl
  have hBridge38 : ((q11EdgeS003G009082P05AtanReduced - ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P05AtanReduced * ((q11EdgeS003G009082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P05AtanDown_exact : rdn q11EdgeS003G009082P05AtanRatio = q11EdgeS003G009082P05AtanDown := by
  have hBridge1 : q11EdgeS003G009082P05AtanRatio = N3.frac (-1439326190400812381373) (15795417621878249525492) := rfl
  have hInt2 : 0 < (15795417621878249525492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-100190822452 : Int) * 15795417621878249525492 ≤ (-1439326190400812381373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569641652920088129936 rfl
  have hInt4 : (-1439326190400812381373 : Int) * 1099511627776 < ((-100190822452 : Int)+1) * 15795417621878249525492 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15225775968958161395555 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P05AtanRatio) = N3.frac (-100190822452) 1099511627776 := root129_rdn_cert (-100190822452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100190822452 : Int) * 274877906944 = (-25047705613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P05AtanRatio) = q11EdgeS003G009082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P05AtanUp_exact : rup q11EdgeS003G009082P05AtanRatio = q11EdgeS003G009082P05AtanUp := by
  have hBridge1 : q11EdgeS003G009082P05AtanRatio = N3.frac (-1439326190400812381373) (15795417621878249525492) := rfl
  have hInt2 : 0 < (15795417621878249525492 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-100190822451 : Int)-1) * 15795417621878249525492 < (-1439326190400812381373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569641652920088129935 rfl
  have hInt4 : (-1439326190400812381373 : Int) * 1099511627776 ≤ (-100190822451 : Int) * 15795417621878249525492 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15225775968958161395556 rfl
  have hBridge5 : (rup q11EdgeS003G009082P05AtanRatio) = N3.frac (-100190822451) 1099511627776 := root129_rup_cert (-100190822451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P05AtanUp = N3.frac (-100190822451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-100190822451 : Int) * 1099511627776 = (-100190822451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P05AtanRatio) = q11EdgeS003G009082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P05AtanH0 : Rat := ((1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G009082P05AtanH1 : Rat := ((5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G009082P05AtanH2 : Rat := ((42452899271058599076279679962720771571346068342508090650588594705613179 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G009082P05AtanH3 : Rat := ((561564771176605038720364868150702993096717128879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G009082P05AtanH4 : Rat := ((825490012976777952258575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G009082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P05AtanP1 : Rat := ((627387556475511705769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G009082P05AtanP2 : Rat := ((393615146020313390089719403451344027881361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G009082P05AtanP3 : Rat := ((246949244653436153663096909302630268053408640237233064271271609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G009082P05AtanP4 : Rat := ((154932883176592632012252345994004477335298527268126962109553558999136775738291212321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G009082P05AtanP5 : Rat := ((97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G009082P05AtanP6 : Rat := ((60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G009082P05AtanH6_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 6 0 = q11EdgeS003G009082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P05AtanH5_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 5 1 = q11EdgeS003G009082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-627387556475511705769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH6)) = q11EdgeS003G009082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P05AtanDown ^ 2) 5 0 q11EdgeS003G009082P05AtanH6 q11EdgeS003G009082P05AtanH5 q11EdgeS003G009082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f72b0b03d068813 : q11EdgeS003G009082P05AtanH4 = N3.frac (825490012976777952258575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanH4_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 4 2 = q11EdgeS003G009082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH4 = N3.frac (825490012976777952258575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2f72b0b03d068813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-627387556475511705769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-627387556475511705769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH5) = N3.frac (-627387556475511705769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-627387556475511705769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825490012976777952258575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH5)) = N3.frac (825490012976777952258575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825490012976777952258575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825490012976777952258575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH5)) = q11EdgeS003G009082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P05AtanDown ^ 2) 4 1 q11EdgeS003G009082P05AtanH5 q11EdgeS003G009082P05AtanH4 q11EdgeS003G009082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9fa4ca43246d74bd : q11EdgeS003G009082P05AtanH3 = N3.frac (561564771176605038720364868150702993096717128879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanH3_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 3 3 = q11EdgeS003G009082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH3 = N3.frac (561564771176605038720364868150702993096717128879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9fa4ca43246d74bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P05AtanH4 = N3.frac (825490012976777952258575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2f72b0b03d068813
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-627387556475511705769 : Int) * (825490012976777952258575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-517902162136439168388053678756725844407219175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH4) = N3.frac (-517902162136439168388053678756725844407219175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-517902162136439168388053678756725844407219175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561564771176605038720364868150702993096717128879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH4)) = N3.frac (561564771176605038720364868150702993096717128879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561564771176605038720364868150702993096717128879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561564771176605038720364868150702993096717128879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH4)) = q11EdgeS003G009082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P05AtanDown ^ 2) 3 2 q11EdgeS003G009082P05AtanH4 q11EdgeS003G009082P05AtanH3 q11EdgeS003G009082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ece087f3e2613274 : q11EdgeS003G009082P05AtanH2 = N3.frac (42452899271058599076279679962720771571346068342508090650588594705613179) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanH2_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 2 4 = q11EdgeS003G009082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH2 = N3.frac (42452899271058599076279679962720771571346068342508090650588594705613179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ece087f3e2613274
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P05AtanH3 = N3.frac (561564771176605038720364868150702993096717128879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9fa4ca43246d74bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-627387556475511705769 : Int) * (561564771176605038720364868150702993096717128879 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-50331249941602871694574387023664683139033684559235231895904785828993 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH3) = N3.frac (-50331249941602871694574387023664683139033684559235231895904785828993) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-50331249941602871694574387023664683139033684559235231895904785828993 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42452899271058599076279679962720771571346068342508090650588594705613179 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH3)) = N3.frac (42452899271058599076279679962720771571346068342508090650588594705613179) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42452899271058599076279679962720771571346068342508090650588594705613179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42452899271058599076279679962720771571346068342508090650588594705613179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH3)) = q11EdgeS003G009082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P05AtanDown ^ 2) 2 3 q11EdgeS003G009082P05AtanH3 q11EdgeS003G009082P05AtanH2 q11EdgeS003G009082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d4be724c4b6e295 : q11EdgeS003G009082P05AtanH1 = N3.frac (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanH1_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 1 5 = q11EdgeS003G009082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH1 = N3.frac (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d4be724c4b6e295
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P05AtanH2 = N3.frac (42452899271058599076279679962720771571346068342508090650588594705613179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ece087f3e2613274
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-627387556475511705769 : Int) * (42452899271058599076279679962720771571346068342508090650588594705613179 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-26634420738970486554471577125390794352167853867753693344456901110773855486523249145376729651 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH2) = N3.frac (-26634420738970486554471577125390794352167853867753693344456901110773855486523249145376729651) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-26634420738970486554471577125390794352167853867753693344456901110773855486523249145376729651 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH2)) = N3.frac (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH2)) = q11EdgeS003G009082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P05AtanDown ^ 2) 1 4 q11EdgeS003G009082P05AtanH2 q11EdgeS003G009082P05AtanH1 q11EdgeS003G009082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_571c3cd21d1107ee : q11EdgeS003G009082P05AtanH0 = N3.frac (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanH0_exact : hsum (-q11EdgeS003G009082P05AtanDown ^ 2) 0 6 = q11EdgeS003G009082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge8 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (-627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P05AtanH0 = N3.frac (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_571c3cd21d1107ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P05AtanH1 = N3.frac (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6d4be724c4b6e295
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-627387556475511705769 : Int) * (5351140556784072781194225040275367550823708705410318008334953885184792775888685655178792342989 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-3357238998277768615885638462529074268506385141108916919948489382594884429481432811896498721860891340572135498003541 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH1) = N3.frac (-3357238998277768615885638462529074268506385141108916919948489382594884429481432811896498721860891340572135498003541) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-3357238998277768615885638462529074268506385141108916919948489382594884429481432811896498721860891340572135498003541 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH1)) = N3.frac (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P05AtanDown ^ 2)) * q11EdgeS003G009082P05AtanH1)) = q11EdgeS003G009082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P05AtanDown ^ 2) 0 5 q11EdgeS003G009082P05AtanH1 q11EdgeS003G009082P05AtanH0 q11EdgeS003G009082P05AtanH1_exact hBridge33
theorem q11EdgeS003G009082P05AtanP0_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_39acf31ac5e034e2 : q11EdgeS003G009082P05AtanP1 = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanP1_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP1 = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_39acf31ac5e034e2
  have hBridge2 : q11EdgeS003G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge10 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (627387556475511705769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05AtanP0 * (q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (627387556475511705769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (627387556475511705769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P05AtanP0 * (q11EdgeS003G009082P05AtanDown ^ 2)) = q11EdgeS003G009082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05AtanDown ^ 2) 0 q11EdgeS003G009082P05AtanP0 q11EdgeS003G009082P05AtanP1 q11EdgeS003G009082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_552e20c1023e8bc4 : q11EdgeS003G009082P05AtanP2 = N3.frac (393615146020313390089719403451344027881361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanP2_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP2 = N3.frac (393615146020313390089719403451344027881361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_552e20c1023e8bc4
  have hBridge2 : q11EdgeS003G009082P05AtanP1 = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_39acf31ac5e034e2
  have hBridge3 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge10 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (627387556475511705769 : Int) * (627387556475511705769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (393615146020313390089719403451344027881361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05AtanP1 * (q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (393615146020313390089719403451344027881361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393615146020313390089719403451344027881361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (393615146020313390089719403451344027881361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P05AtanP1 * (q11EdgeS003G009082P05AtanDown ^ 2)) = q11EdgeS003G009082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05AtanDown ^ 2) 1 q11EdgeS003G009082P05AtanP1 q11EdgeS003G009082P05AtanP2 q11EdgeS003G009082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a738f164fee8be9 : q11EdgeS003G009082P05AtanP3 = N3.frac (246949244653436153663096909302630268053408640237233064271271609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanP3_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP3 = N3.frac (246949244653436153663096909302630268053408640237233064271271609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0a738f164fee8be9
  have hBridge2 : q11EdgeS003G009082P05AtanP2 = N3.frac (393615146020313390089719403451344027881361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_552e20c1023e8bc4
  have hBridge3 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge10 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393615146020313390089719403451344027881361 : Int) * (627387556475511705769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (246949244653436153663096909302630268053408640237233064271271609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05AtanP2 * (q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (246949244653436153663096909302630268053408640237233064271271609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246949244653436153663096909302630268053408640237233064271271609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (246949244653436153663096909302630268053408640237233064271271609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P05AtanP2 * (q11EdgeS003G009082P05AtanDown ^ 2)) = q11EdgeS003G009082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05AtanDown ^ 2) 2 q11EdgeS003G009082P05AtanP2 q11EdgeS003G009082P05AtanP3 q11EdgeS003G009082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_072f58d5a1a9e138 : q11EdgeS003G009082P05AtanP4 = N3.frac (154932883176592632012252345994004477335298527268126962109553558999136775738291212321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanP4_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP4 = N3.frac (154932883176592632012252345994004477335298527268126962109553558999136775738291212321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_072f58d5a1a9e138
  have hBridge2 : q11EdgeS003G009082P05AtanP3 = N3.frac (246949244653436153663096909302630268053408640237233064271271609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0a738f164fee8be9
  have hBridge3 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge10 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246949244653436153663096909302630268053408640237233064271271609 : Int) * (627387556475511705769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (154932883176592632012252345994004477335298527268126962109553558999136775738291212321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05AtanP3 * (q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (154932883176592632012252345994004477335298527268126962109553558999136775738291212321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154932883176592632012252345994004477335298527268126962109553558999136775738291212321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (154932883176592632012252345994004477335298527268126962109553558999136775738291212321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P05AtanP3 * (q11EdgeS003G009082P05AtanDown ^ 2)) = q11EdgeS003G009082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05AtanDown ^ 2) 3 q11EdgeS003G009082P05AtanP3 q11EdgeS003G009082P05AtanP4 q11EdgeS003G009082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a464080119c446a9 : q11EdgeS003G009082P05AtanP5 = N3.frac (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanP5_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP5 = N3.frac (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a464080119c446a9
  have hBridge2 : q11EdgeS003G009082P05AtanP4 = N3.frac (154932883176592632012252345994004477335298527268126962109553558999136775738291212321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_072f58d5a1a9e138
  have hBridge3 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge10 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154932883176592632012252345994004477335298527268126962109553558999136775738291212321 : Int) * (627387556475511705769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05AtanP4 * (q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P05AtanP4 * (q11EdgeS003G009082P05AtanDown ^ 2)) = q11EdgeS003G009082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05AtanDown ^ 2) 4 q11EdgeS003G009082P05AtanP4 q11EdgeS003G009082P05AtanP5 q11EdgeS003G009082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20aa72962b9f758e : q11EdgeS003G009082P05AtanP6 = N3.frac (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanP6_exact : (q11EdgeS003G009082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P05AtanP6 = N3.frac (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20aa72962b9f758e
  have hBridge2 : q11EdgeS003G009082P05AtanP5 = N3.frac (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a464080119c446a9
  have hBridge3 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25047705613 : Int) * (-25047705613 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627387556475511705769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P05AtanDown ^ 2) = (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanDown) := pow_two q11EdgeS003G009082P05AtanDown
  have hBridge10 : (q11EdgeS003G009082P05AtanDown ^ 2) = N3.frac (627387556475511705769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97202962993868367364785127109828287639731378417880633911718023009944071330910927944202946176021659579849 : Int) * (627387556475511705769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P05AtanP5 * (q11EdgeS003G009082P05AtanDown ^ 2)) = N3.frac (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P05AtanP5 * (q11EdgeS003G009082P05AtanDown ^ 2)) = q11EdgeS003G009082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P05AtanDown ^ 2) 5 q11EdgeS003G009082P05AtanP5 q11EdgeS003G009082P05AtanP6 q11EdgeS003G009082P05AtanP5_exact hBridge19
def q11EdgeS003G009082P05AtanSeries : QI := ⟨((-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171 : Rat) / (6435 * 2 ^ 494)), ((-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G009082P05AtanShifted : QI := ⟨((4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813 : Rat) / (613689422607421875 * 2 ^ 494)), ((4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G009082P05AtanPositive : QI := ⟨((44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349 : Rat) / (613689422607421875 * 2 ^ 494)), ((44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G009082P05AtanValue : QI := ⟨((778833412527 : Rat) / 549755813888), ((48677088283 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_74b51745c73ac24b : q11EdgeS003G009082P05AtanSeries.lo = N3.frac (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_242c1a2187b1eb0c : q11EdgeS003G009082P05AtanSeries.hi = N3.frac (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanSeries_exact : atser q11EdgeS003G009082P05AtanRatio = q11EdgeS003G009082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P05AtanRatio q11EdgeS003G009082P05AtanDown q11EdgeS003G009082P05AtanUp q11EdgeS003G009082P05AtanH0 q11EdgeS003G009082P05AtanP6 q11EdgeS003G009082P05AtanSeries
    q11EdgeS003G009082P05AtanDown_exact q11EdgeS003G009082P05AtanUp_exact q11EdgeS003G009082P05AtanH0_exact q11EdgeS003G009082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P05AtanDown = N3.frac (-25047705613) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G009082P05AtanUp = N3.frac (-100190822451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P05AtanH0 = N3.frac (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_571c3cd21d1107ee
  have hBridge7 : q11EdgeS003G009082P05AtanP6 = N3.frac (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20aa72962b9f758e
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25047705613 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25047705612 rfl
  have hBridge11 : q11EdgeS003G009082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-25047705613 : Int) * (1215642327702676432013997164635663977826148048538915839369701837811257132876213520478732363538641186296882917952113579 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-30449051154998713861279809675210805717377916013557198718715087105081440921729820231081635069331579384401412948392973757931818927 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanH0) = N3.frac (-30449051154998713861279809675210805717377916013557198718715087105081440921729820231081635069331579384401412948392973757931818927) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G009082P05AtanDown) = N3.frac (25047705613) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25047705613) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25047705613 : Int) * (60983929434902664725718031816064620216112012062362324298043542938552638687788771344455656172724366198140806032148237849448881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) = N3.frac (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) / (13 : Rat)) = N3.frac (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-30449051154998713861279809675210805717377916013557198718715087105081440921729820231081635069331579384401412948392973757931818927 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanH0) - (((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) / (13 : Rat))) = N3.frac (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-30449051154998713861279809675210805717377916013557198718715087105081440921729820231081635069331579384401412948392973757931818927 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1527507511609407393359024650974554371357822117571156496359831535380391442156087762562895495547146204723038937415783675629699785580269053 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-29908648350785474299332092840695239021311503355871351945718511582379752467678188287373533987213916012832454218905293921438948491617747963838067391050701 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanH0) + (((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) / (13 : Rat))) = N3.frac (-29908648350785474299332092840695239021311503355871351945718511582379752467678188287373533987213916012832454218905293921438948491617747963838067391050701) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-100190822451 : Int) * 274877906944 - (-25047705613 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G009082P05AtanUp - q11EdgeS003G009082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-29908648350785474299332092840695239021311503355871351945718511582379752467678188287373533987213916012832454218905293921438948491617747963838067391050701 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanH0) + (((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P05AtanUp - q11EdgeS003G009082P05AtanDown)) = N3.frac (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G009082P05AtanSeries.lo = N3.frac (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74b51745c73ac24b
  have hBridge53 : q11EdgeS003G009082P05AtanSeries.hi = N3.frac (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_242c1a2187b1eb0c
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanH0) - (((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) / (13 : Rat))) = q11EdgeS003G009082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G009082P05AtanDown * q11EdgeS003G009082P05AtanH0) + (((-q11EdgeS003G009082P05AtanDown) * q11EdgeS003G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P05AtanUp - q11EdgeS003G009082P05AtanDown)) = q11EdgeS003G009082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ec26acf9f6ee9af7 : q11EdgeS003G009082P05AtanShifted.lo = N3.frac (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c6bfea897d44836 : q11EdgeS003G009082P05AtanShifted.hi = N3.frac (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanShifted_exact : atanS q11EdgeS003G009082P05AtanReduced = q11EdgeS003G009082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P05AtanReduced q11EdgeS003G009082P05AtanRatio q11EdgeS003G009082P05AtanIndex q11EdgeS003G009082P05AtanSeries q11EdgeS003G009082P05AtanShifted
    q11EdgeS003G009082P05AtanIndex_exact q11EdgeS003G009082P05AtanRatio_exact q11EdgeS003G009082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082P05AtanSeries.lo = N3.frac (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_74b51745c73ac24b
  have hBridge9 : q11EdgeS003G009082P05AtanSeries.hi = N3.frac (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_242c1a2187b1eb0c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-29908648350786986531768586154014664455715968164698996189614907027311148700898214874901268514098853279373045893647969729986990117456621366625791857413171 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G009082P05AtanSeries.lo) = N3.frac (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-29908648350486133039118190098891405504270907568443148287733046512433423544047633802956912186471257490506497832064749484540623828897601073503338731123661 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G009082P05AtanSeries.hi) = N3.frac (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082P05AtanShifted.lo = N3.frac (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec26acf9f6ee9af7
  have hBridge21 : q11EdgeS003G009082P05AtanShifted.hi = N3.frac (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c6bfea897d44836
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G009082P05AtanSeries.lo) = q11EdgeS003G009082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G009082P05AtanSeries.hi) = q11EdgeS003G009082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_40b333064580ab4c : q11EdgeS003G009082P05AtanPositive.lo = N3.frac (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ebcecfec8439eda : q11EdgeS003G009082P05AtanPositive.hi = N3.frac (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P05AtanPositive_exact : atanP q11EdgeS003G009082P05AtanMagnitude = q11EdgeS003G009082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P05AtanMagnitude q11EdgeS003G009082P05AtanReduced q11EdgeS003G009082P05AtanShifted q11EdgeS003G009082P05AtanPositive
    q11EdgeS003G009082P05AtanReduced_exact q11EdgeS003G009082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P05AtanMagnitude = N3.frac (3801235098700812381373) (590477227075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt7 : (1 : Int) * 590477227075000000000 < (3801235098700812381373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3210757871625812381372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P05AtanShifted.lo = N3.frac (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec26acf9f6ee9af7
  have hBridge24 : q11EdgeS003G009082P05AtanShifted.hi = N3.frac (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c6bfea897d44836
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4837129797915733744107655987288001354289826319353055319376727512201658139826782191701719700205971537073406784876960884572933495139552419015819549460505074848065861571 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P05AtanShifted.hi) = N3.frac (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4837129797887042119150699653395191130651480080086442988091448631479211915913519185920790303266851405329250361621814616248231479482576021868453701970858722007707338813 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P05AtanShifted.lo) = N3.frac (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P05AtanPositive.lo = N3.frac (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40b333064580ab4c
  have hBridge46 : q11EdgeS003G009082P05AtanPositive.hi = N3.frac (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ebcecfec8439eda
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P05AtanShifted.hi) = q11EdgeS003G009082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P05AtanShifted.lo) = q11EdgeS003G009082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P05AtanValue_exact : atanI q11EdgeS003G009082P05AtanArgument = q11EdgeS003G009082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P05AtanArgument q11EdgeS003G009082P05AtanMagnitude q11EdgeS003G009082P05AtanPositive q11EdgeS003G009082P05AtanValue
    q11EdgeS003G009082P05AtanMagnitude_exact q11EdgeS003G009082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P05AtanArgument = N3.frac (3801235098700812381373) (590477227075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt7 : (0 : Int) * 590477227075000000000 ≤ (3801235098700812381373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3801235098700812381373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P05AtanPositive.lo = N3.frac (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40b333064580ab4c
  have hBridge10 : q11EdgeS003G009082P05AtanPositive.hi = N3.frac (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ebcecfec8439eda
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1557666825054 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7947102146919048372837097996927529960142079369053515862178688062278711740536610766363396854039981364011079669955677256472263324334507059997238578531092214739657293824 rfl
  have hInt13 : (44467349091065304013061200335190817660330598730249773723738697441566887151819897730403452039210251698326564959962360606145340143389314211366172850186507159191506700349 : Int) * 1099511627776 < ((1557666825054 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23441103980086279766132555399508446879689528518523186256225491680204518164627751367189993416606223064759992676554090897171811243628336871168350925468907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P05AtanPositive.lo) = N3.frac (1557666825054) 1099511627776 := root129_rdn_cert (1557666825054 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1557666825056 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8105671452433772905265796967661921515940603962767404224050805606594101737863530986518564202062898061879948492481800862838620708771541524552226147825933702531280535551 rfl
  have hInt17 : (44467349091093995638175097699718654524663793236498565939223134361727216886325181634896797585675193640738488334570737896613897520778839449281759070515967731687693170627 : Int) * 1099511627776 ≤ (1557666825056 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23282534674571555233703856428774055323891003924809297894353374135889128167300831147034826068583306366891123854027967290805453859191302406613363356174066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G009082P05AtanPositive.hi) = N3.frac (1557666825056) 1099511627776 := root129_rup_cert (1557666825056 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P05AtanValue.lo = N3.frac (778833412527) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082P05AtanValue.hi = N3.frac (48677088283) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1557666825054 : Int) * 549755813888 = (778833412527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P05AtanPositive.lo) = q11EdgeS003G009082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1557666825056 : Int) * 34359738368 = (48677088283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P05AtanPositive.hi) = q11EdgeS003G009082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P05 : EV := ⟨⟨((-4646742835 : Rat) / 8589934592), ((-594783082877 : Rat) / 1099511627776)⟩, ⟨((231103781307 : Rat) / 549755813888), ((462207562615 : Rat) / 1099511627776)⟩, ⟨((778833412527 : Rat) / 549755813888), ((48677088283 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G009082P05AtU_exact : edge q11EdgeS003G009082P05U q11EdgeS003G009082Y = q11EdgeS003G009082P05 := by
  refine q11Edge082_exact q11EdgeS003G009082P05U q11EdgeS003G009082Y q11EdgeS003G009082P05LogArgument q11EdgeS003G009082P05AtanArgument q11EdgeS003G009082P05LogValue q11EdgeS003G009082P05AtanValue q11EdgeS003G009082P05
    q11EdgeS003G009082P05LogArgument_exact q11EdgeS003G009082P05AtanArgument_exact q11EdgeS003G009082P05LogValue_exact q11EdgeS003G009082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P05U = N3.frac (3801235098700812381373) (2526594714493940322500) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (2526594714493940322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2526594714493940322499 rfl
  have hInt18 : (0 : Int) * 2526594714493940322500 ≤ (3801235098700812381373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3801235098700812381373 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P05LogValue.lo = N3.frac (231103781307) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G009082P05LogValue.hi = N3.frac (462207562615) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (231103781307 : Int) * (549755813888 : Int) = (231103781307 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) = N3.frac (231103781307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (462207562615 : Int) * (1099511627776 : Int) = (462207562615 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) = N3.frac (462207562615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P05AtanValue.lo = N3.frac (778833412527) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082P05AtanValue.hi = N3.frac (48677088283) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((231103781307 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-318652032581 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) - (1 : Rat)) = N3.frac (-318652032581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3801235098700812381373 : Int) * (-318652032581 : Int) * (1389010133631735152040088698880000 : Int) = (-1211271290519252017720437393513713 : Int) * 2526594714493940322500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1211271290519252017720437393513713) (1389010133631735152040088698880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (778833412527 : Int) * (4340656667599172350125277184 : Int) = (1437135605569695401776640625 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.lo) = N3.frac (1437135605569695401776640625) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1211271290519252017720437393513713 : Int) * 4340656667599172350125277184 + (1437135605569695401776640625 : Int) * 1389010133631735152040088698880000) * (1389010133631735152040088698880000 : Int) = (-751387896736949489151912393513713 : Int) * 1389010133631735152040088698880000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.lo)) = N3.frac (-751387896736949489151912393513713) (1389010133631735152040088698880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((462207562615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-637304065161 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) - (1 : Rat)) = N3.frac (-637304065161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3801235098700812381373 : Int) * (-637304065161 : Int) * (2778020267263470304080177397760000 : Int) = (-2422542581034702800342173974646053 : Int) * 2526594714493940322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2422542581034702800342173974646053) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (271291041724948271882829824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (48677088283 : Int) * (271291041724948271882829824 : Int) = (89820975348221290194453125 : Int) * 1010637885797576129 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.hi) = N3.frac (89820975348221290194453125) (271291041724948271882829824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (271291041724948271882829824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2422542581034702800342173974646053 : Int) * 271291041724948271882829824 + (89820975348221290194453125 : Int) * 2778020267263470304080177397760000) * (2778020267263470304080177397760000 : Int) = (-1502775793468916788750973974646053 : Int) * 2778020267263470304080177397760000 * 271291041724948271882829824 := rfl
  have hBridge77 : ((q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.hi)) = N3.frac (-1502775793468916788750973974646053) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1389010133631735152040088698880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-594783082880 : Int) * 1389010133631735152040088698880000 ≤ (-751387896736949489151912393513713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615872631958628132883558366707712 rfl
  have hInt80 : (-751387896736949489151912393513713 : Int) * 1099511627776 < ((-594783082880 : Int)+1) * 1389010133631735152040088698880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773137501673107019156530332172287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.lo))) = N3.frac (-594783082880) 1099511627776 := root129_rdn_cert (-594783082880 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2778020267263470304080177397760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-594783082877 : Int)-1) * 2778020267263470304080177397760000 < (-1502775793468916788750973974646053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153680074533893960334164069711871 rfl
  have hInt84 : (-1502775793468916788750973974646053 : Int) * 1099511627776 ≤ (-594783082877 : Int) * 2778020267263470304080177397760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1624340192729576343746013328048128 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.hi))) = N3.frac (-594783082877) 1099511627776 := root129_rup_cert (-594783082877 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P05.g.lo = N3.frac (-4646742835) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-594783082880 : Int) * 8589934592 = (-4646742835 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.lo))) = q11EdgeS003G009082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P05.g.hi = N3.frac (-594783082877) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-594783082877 : Int) * 1099511627776 = (-594783082877 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P05AtanValue.hi))) = q11EdgeS003G009082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P05.l.lo = N3.frac (231103781307) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (231103781307 : Int) * 549755813888 = (231103781307 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.lo) = q11EdgeS003G009082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P05.l.hi = N3.frac (462207562615) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (462207562615 : Int) * 1099511627776 = (462207562615 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P05LogValue.hi) = q11EdgeS003G009082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P05.a.lo = N3.frac (778833412527) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (778833412527 : Int) * 549755813888 = (778833412527 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082P05AtanValue.lo = q11EdgeS003G009082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P05.a.hi = N3.frac (48677088283) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (48677088283 : Int) * 34359738368 = (48677088283 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G009082P05AtanValue.hi = q11EdgeS003G009082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P05_exact : edge (q11EdgeS003G009082X - pinnedEdge 5) q11EdgeS003G009082Y = q11EdgeS003G009082P05 := by
  rw [q11EdgeS003G009082P05U_exact]
  exact q11EdgeS003G009082P05AtU_exact

end Li2Lean.P0.Q11Data
end
