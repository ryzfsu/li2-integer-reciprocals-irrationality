/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082P02U : Rat := ((9464927678510428663229 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082P02LogArgument : Rat := ((92289669563888834035644443324769743896706441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082P02AtanArgument : Rat := ((9464927678510428663229 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082P02U_exact : q11EdgeS003G022082X - pinnedEdge 2 = q11EdgeS003G022082P02U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (16 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (9464927678510428663229 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 2) = N3.frac (9464927678510428663229) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P02U = N3.frac (9464927678510428663229) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9464927678510428663229 : Int) * 5103156446461967605000 = (9464927678510428663229 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 2) = q11EdgeS003G022082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P02LogArgument_exact : q11EdgeS003G022082P02U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P02LogArgument := by
  have hBridge1 : q11EdgeS003G022082P02U = N3.frac (9464927678510428663229) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9464927678510428663229 : Int) * (9464927678510428663229 : Int) * (26042205717066336838811277728069436025000000 : Int) = (89584855959432812448741943324769743896706441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082P02U * q11EdgeS003G022082P02U) = N3.frac (89584855959432812448741943324769743896706441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02U ^ 2) = (q11EdgeS003G022082P02U * q11EdgeS003G022082P02U) := pow_two q11EdgeS003G022082P02U
  have hBridge8 : (q11EdgeS003G022082P02U ^ 2) = N3.frac (89584855959432812448741943324769743896706441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((89584855959432812448741943324769743896706441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (92289669563888834035644443324769743896706441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P02U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (92289669563888834035644443324769743896706441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P02LogArgument = N3.frac (92289669563888834035644443324769743896706441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92289669563888834035644443324769743896706441 : Int) * 26042205717066336838811277728069436025000000 = (92289669563888834035644443324769743896706441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P02U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P02AtanArgument_exact : q11EdgeS003G022082P02U / q11EdgeS003G022082Y = q11EdgeS003G022082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P02U = N3.frac (9464927678510428663229) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9464927678510428663229 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (9464927678510428663229 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P02U / q11EdgeS003G022082Y) = N3.frac (9464927678510428663229) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P02AtanArgument = N3.frac (9464927678510428663229) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9464927678510428663229 : Int) * 1644631753450000000000 = (9464927678510428663229 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P02U / q11EdgeS003G022082Y) = q11EdgeS003G022082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P02LogK : Int := 2
def q11EdgeS003G022082P02LogDown : Rat := ((487063029105 : Rat) / 549755813888)
def q11EdgeS003G022082P02LogUp : Rat := ((974126058211 : Rat) / 1099511627776)
def q11EdgeS003G022082P02LogY : Rat := ((-62692784783 : Rat) / 1036818842993)
theorem q11EdgeS003G022082P02LogK_exact : logRed q11EdgeS003G022082P02LogArgument = q11EdgeS003G022082P02LogK := by
  have hBridge1 : q11EdgeS003G022082P02LogArgument = N3.frac (92289669563888834035644443324769743896706441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3103415745002772427975615917470397606343161 : Int) * 92289669563888834035644443324769743896706441 + (-10998039748913415061308665581849344349959437 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P02LogArgument.num = (92289669563888834035644443324769743896706441 : Int) ∧ q11EdgeS003G022082P02LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (3103415745002772427975615917470397606343161) (-10998039748913415061308665581849344349959437) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 92289669563888834035644443324769743896706441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92289669563888834035644443324769743896706441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92289669563888834035644443324769743896706441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92289669563888834035644443324769743896706441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (92289669563888834035644443324769743896706441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P02LogArgument / pow2z (2 : Int)) = N3.frac (92289669563888834035644443324769743896706441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (104168822868265347355245110912277744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104168822868265347355245110912277744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (92289669563888834035644443324769743896706441 : Int) * 3 ≤ (4 : Int) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139806282781394887314047113674801744709880677 rfl
  have hBridge42 : (q11EdgeS003G022082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (104168822868265347355245110912277744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104168822868265347355245110912277744099999999 rfl
  have hInt45 : (2 : Int) * 104168822868265347355245110912277744100000000 ≤ (92289669563888834035644443324769743896706441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68531362955135807396443108149753743490119323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92289669563888834035644443324769743896706441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G022082P02LogDown_exact : rdn (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK) = q11EdgeS003G022082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogArgument = N3.frac (92289669563888834035644443324769743896706441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92289669563888834035644443324769743896706441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (92289669563888834035644443324769743896706441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK) = N3.frac (92289669563888834035644443324769743896706441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104168822868265347355245110912277744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (974126058210 : Int) * 104168822868265347355245110912277744100000000 ≤ (92289669563888834035644443324769743896706441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61547019740764623835582579418256088133705216 rfl
  have hInt18 : (92289669563888834035644443324769743896706441 : Int) * 1099511627776 < ((974126058210 : Int)+1) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42621803127500723519662531494021655966294783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK)) = N3.frac (974126058210) 1099511627776 := root129_rdn_cert (974126058210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P02LogDown = N3.frac (487063029105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (974126058210 : Int) * 549755813888 = (487063029105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK)) = q11EdgeS003G022082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P02LogUp_exact : rup (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK) = q11EdgeS003G022082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogArgument = N3.frac (92289669563888834035644443324769743896706441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92289669563888834035644443324769743896706441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (92289669563888834035644443324769743896706441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK) = N3.frac (92289669563888834035644443324769743896706441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104168822868265347355245110912277744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((974126058211 : Int)-1) * 104168822868265347355245110912277744100000000 < (92289669563888834035644443324769743896706441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61547019740764623835582579418256088133705215 rfl
  have hInt18 : (92289669563888834035644443324769743896706441 : Int) * 1099511627776 ≤ (974126058211 : Int) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42621803127500723519662531494021655966294784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK)) = N3.frac (974126058211) 1099511627776 := root129_rup_cert (974126058211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P02LogUp = N3.frac (974126058211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (974126058211 : Int) * 1099511627776 = (974126058211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P02LogArgument / pow2z q11EdgeS003G022082P02LogK)) = q11EdgeS003G022082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P02LogY_exact : logCoordinate q11EdgeS003G022082P02LogDown = q11EdgeS003G022082P02LogY := by
  have hBridge1 : q11EdgeS003G022082P02LogDown = N3.frac (487063029105) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((487063029105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-62692784783 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P02LogDown - (1 : Rat)) = N3.frac (-62692784783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((487063029105 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1036818842993 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P02LogDown + (1 : Rat)) = N3.frac (1036818842993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62692784783 : Int) * 549755813888 * (1036818842993 : Int) = (-62692784783 : Int) * 549755813888 * (1036818842993 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P02LogDown - (1 : Rat)) / (q11EdgeS003G022082P02LogDown + (1 : Rat))) = N3.frac (-62692784783) (1036818842993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P02LogDown = ((q11EdgeS003G022082P02LogDown - (1 : Rat)) / (q11EdgeS003G022082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P02LogDown = N3.frac (-62692784783) (1036818842993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt23 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62692784783 : Int) * 1036818842993 = (-62692784783 : Int) * 1036818842993 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P02LogDown = q11EdgeS003G022082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P02LogH0 : Rat := ((4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332 : Rat) / 4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785)
def q11EdgeS003G022082P02LogH1 : Rat := ((1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523 : Rat) / 4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465)
def q11EdgeS003G022082P02LogH2 : Rat := ((863150369210833669347489399023445170923217746850505027946015759209152463712 : Rat) / 4304478345529953460243815409292820530432786618981154804723853546063664863785)
def q11EdgeS003G022082P02LogH3 : Rat := ((114731760551930867223349211694675173360084381321519 : Rat) / 800838162011488527532266235061278376922427910635893)
def q11EdgeS003G022082P02LogH4 : Rat := ((11860299912413403044392340 : Rat) / 106424338005348975334606851)
def q11EdgeS003G022082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P02LogP1 : Rat := ((3930385263847556357089 : Rat) / 1074993313185343185198049)
def q11EdgeS003G022082P02LogP2 : Rat := ((15447928322270025200647494137255976480553921 : Rat) / 1155610623393201338430398607592032289931353406401)
def q11EdgeS003G022082P02LogP3 : Rat := ((60716309834823411608658699164990805632852897555817967531595095969 : Rat) / 1242273692793637362263727390849298854381756599994561271204575337969311649)
def q11EdgeS003G022082P02LogP4 : Rat := ((238638489449992395573545228451475828343671590586595722567421040678319125895862988474241 : Rat) / 1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801)
def q11EdgeS003G022082P02LogP5 : Rat := ((937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449 : Rat) / 1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249)
def q11EdgeS003G022082P02LogP6 : Rat := ((3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961 : Rat) / 1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201)
theorem q11EdgeS003G022082P02LogH6_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 6 0 = q11EdgeS003G022082P02LogH6 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P02LogH5_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 5 1 = q11EdgeS003G022082P02LogH5 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3930385263847556357089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1074993313185343185198049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH6)) = q11EdgeS003G022082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 5 0 q11EdgeS003G022082P02LogH6 q11EdgeS003G022082P02LogH5 q11EdgeS003G022082P02LogH6_exact hBridge32
theorem q11EdgeS003G022082P02LogH4_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 4 2 = q11EdgeS003G022082P02LogH4 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH4 = N3.frac (11860299912413403044392340) (106424338005348975334606851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11824926445038775037178539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3930385263847556357089 : Int) * (1 : Int) * (11824926445038775037178539 : Int) = (3930385263847556357089 : Int) * 1074993313185343185198049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH5) = N3.frac (3930385263847556357089) (11824926445038775037178539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11824926445038775037178539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106424338005348975334606851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11824926445038775037178539 + (3930385263847556357089 : Int) * 9) * (106424338005348975334606851 : Int) = (11860299912413403044392340 : Int) * 9 * 11824926445038775037178539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH5)) = N3.frac (11860299912413403044392340) (106424338005348975334606851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106424338005348975334606851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106424338005348975334606851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11860299912413403044392340 : Int) * 106424338005348975334606851 = (11860299912413403044392340 : Int) * 106424338005348975334606851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH5)) = q11EdgeS003G022082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 4 1 q11EdgeS003G022082P02LogH5 q11EdgeS003G022082P02LogH4 q11EdgeS003G022082P02LogH5_exact hBridge32
theorem q11EdgeS003G022082P02LogH3_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 3 3 = q11EdgeS003G022082P02LogH3 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH3 = N3.frac (114731760551930867223349211694675173360084381321519) (800838162011488527532266235061278376922427910635893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P02LogH4 = N3.frac (11860299912413403044392340) (106424338005348975334606851) := rfl
  have hInt19 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106424338005348975334606851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114405451715926932504609462151611196703203987233699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3930385263847556357089 : Int) * (11860299912413403044392340 : Int) * (114405451715926932504609462151611196703203987233699 : Int) = (46615548000562102677107077580568093840056298260 : Int) * 1074993313185343185198049 * 106424338005348975334606851 := rfl
  have hBridge23 : ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH4) = N3.frac (46615548000562102677107077580568093840056298260) (114405451715926932504609462151611196703203987233699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114405451715926932504609462151611196703203987233699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (800838162011488527532266235061278376922427910635893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114405451715926932504609462151611196703203987233699 + (46615548000562102677107077580568093840056298260 : Int) * 7) * (800838162011488527532266235061278376922427910635893 : Int) = (114731760551930867223349211694675173360084381321519 : Int) * 7 * 114405451715926932504609462151611196703203987233699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH4)) = N3.frac (114731760551930867223349211694675173360084381321519) (800838162011488527532266235061278376922427910635893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (800838162011488527532266235061278376922427910635893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800838162011488527532266235061278376922427910635893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114731760551930867223349211694675173360084381321519 : Int) * 800838162011488527532266235061278376922427910635893 = (114731760551930867223349211694675173360084381321519 : Int) * 800838162011488527532266235061278376922427910635893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH4)) = q11EdgeS003G022082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 3 2 q11EdgeS003G022082P02LogH4 q11EdgeS003G022082P02LogH3 q11EdgeS003G022082P02LogH4_exact hBridge32
theorem q11EdgeS003G022082P02LogH2_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 2 4 = q11EdgeS003G022082P02LogH2 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH2 = N3.frac (863150369210833669347489399023445170923217746850505027946015759209152463712) (4304478345529953460243815409292820530432786618981154804723853546063664863785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P02LogH3 = N3.frac (114731760551930867223349211694675173360084381321519) (800838162011488527532266235061278376922427910635893) := rfl
  have hInt19 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (800838162011488527532266235061278376922427910635893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (860895669105990692048763081858564106086557323796230960944770709212732972757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3930385263847556357089 : Int) * (114731760551930867223349211694675173360084381321519 : Int) * (860895669105990692048763081858564106086557323796230960944770709212732972757 : Int) = (450940020968595459745263432976212967332084610854813400249009999283898191 : Int) * 1074993313185343185198049 * 800838162011488527532266235061278376922427910635893 := rfl
  have hBridge23 : ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH3) = N3.frac (450940020968595459745263432976212967332084610854813400249009999283898191) (860895669105990692048763081858564106086557323796230960944770709212732972757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (860895669105990692048763081858564106086557323796230960944770709212732972757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4304478345529953460243815409292820530432786618981154804723853546063664863785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 860895669105990692048763081858564106086557323796230960944770709212732972757 + (450940020968595459745263432976212967332084610854813400249009999283898191 : Int) * 5) * (4304478345529953460243815409292820530432786618981154804723853546063664863785 : Int) = (863150369210833669347489399023445170923217746850505027946015759209152463712 : Int) * 5 * 860895669105990692048763081858564106086557323796230960944770709212732972757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH3)) = N3.frac (863150369210833669347489399023445170923217746850505027946015759209152463712) (4304478345529953460243815409292820530432786618981154804723853546063664863785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4304478345529953460243815409292820530432786618981154804723853546063664863785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4304478345529953460243815409292820530432786618981154804723853546063664863785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (863150369210833669347489399023445170923217746850505027946015759209152463712 : Int) * 4304478345529953460243815409292820530432786618981154804723853546063664863785 = (863150369210833669347489399023445170923217746850505027946015759209152463712 : Int) * 4304478345529953460243815409292820530432786618981154804723853546063664863785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH3)) = q11EdgeS003G022082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 2 3 q11EdgeS003G022082P02LogH3 q11EdgeS003G022082P02LogH2 q11EdgeS003G022082P02LogH3_exact hBridge32
theorem q11EdgeS003G022082P02LogH1_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 1 5 = q11EdgeS003G022082P02LogH1 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH1 = N3.frac (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523) (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P02LogH2 = N3.frac (863150369210833669347489399023445170923217746850505027946015759209152463712) (4304478345529953460243815409292820530432786618981154804723853546063664863785) := rfl
  have hInt19 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4304478345529953460243815409292820530432786618981154804723853546063664863785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3930385263847556357089 : Int) * (863150369210833669347489399023445170923217746850505027946015759209152463712 : Int) * (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) = (3392513491630838176495946692555340369989488239931301006396952144127212635120880942026931986454368 : Int) * 1074993313185343185198049 * 4304478345529953460243815409292820530432786618981154804723853546063664863785 := rfl
  have hBridge23 : ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH2) = N3.frac (3392513491630838176495946692555340369989488239931301006396952144127212635120880942026931986454368) (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 + (3392513491630838176495946692555340369989488239931301006396952144127212635120880942026931986454368 : Int) * 3) * (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) = (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523 : Int) * 3 * 4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH2)) = N3.frac (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523) (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523 : Int) * 4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 = (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523 : Int) * 4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH2)) = q11EdgeS003G022082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 1 4 q11EdgeS003G022082P02LogH2 q11EdgeS003G022082P02LogH1 q11EdgeS003G022082P02LogH2_exact hBridge32
theorem q11EdgeS003G022082P02LogH0_exact : hsum (q11EdgeS003G022082P02LogY ^ 2) 0 6 = q11EdgeS003G022082P02LogH0 := by
  have hBridge1 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt2 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge6 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge8 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P02LogH0 = N3.frac (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332) (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P02LogH1 = N3.frac (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523) (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465) := rfl
  have hInt19 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3930385263847556357089 : Int) * (1545820992890233884223116824583675842530854809606416701578061957876776542789677280700648871264039523 : Int) * (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) = (6075672051001973444619534171428371128577786102622035146630672784808238724303412188352651243698354765895818621760397228547 : Int) * 1074993313185343185198049 * 4627285438195809138139862633673361506482595964099456201714995017197947990463669199275865817832755465 := rfl
  have hBridge23 : ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH1) = N3.frac (6075672051001973444619534171428371128577786102622035146630672784808238724303412188352651243698354765895818621760397228547) (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 + (6075672051001973444619534171428371128577786102622035146630672784808238724303412188352651243698354765895818621760397228547 : Int) * 1) * (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) = (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332 : Int) * 1 * 4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH1)) = N3.frac (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332) (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332 : Int) * 4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 = (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332 : Int) * 4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P02LogY ^ 2) * q11EdgeS003G022082P02LogH1)) = q11EdgeS003G022082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 0 5 q11EdgeS003G022082P02LogH1 q11EdgeS003G022082P02LogH0 q11EdgeS003G022082P02LogH1_exact hBridge32
theorem q11EdgeS003G022082P02LogP0_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P02LogP0 := by
  have hBridge1 : q11EdgeS003G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P02LogP1_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P02LogP1 := by
  have hBridge1 : q11EdgeS003G022082P02LogP1 = N3.frac (3930385263847556357089) (1074993313185343185198049) := rfl
  have hBridge2 : q11EdgeS003G022082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt4 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge8 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge10 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3930385263847556357089 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1 * 1074993313185343185198049 := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogP0 * (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3930385263847556357089 : Int) * 1074993313185343185198049 = (3930385263847556357089 : Int) * 1074993313185343185198049 := rfl
  have hBridge19 : (q11EdgeS003G022082P02LogP0 * (q11EdgeS003G022082P02LogY ^ 2)) = q11EdgeS003G022082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 0 q11EdgeS003G022082P02LogP0 q11EdgeS003G022082P02LogP1 q11EdgeS003G022082P02LogP0_exact hBridge19
theorem q11EdgeS003G022082P02LogP2_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P02LogP2 := by
  have hBridge1 : q11EdgeS003G022082P02LogP2 = N3.frac (15447928322270025200647494137255976480553921) (1155610623393201338430398607592032289931353406401) := rfl
  have hBridge2 : q11EdgeS003G022082P02LogP1 = N3.frac (3930385263847556357089) (1074993313185343185198049) := rfl
  have hBridge3 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt4 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge8 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge10 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge9.trans hBridge8
  have hInt11 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1155610623393201338430398607592032289931353406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3930385263847556357089 : Int) * (3930385263847556357089 : Int) * (1155610623393201338430398607592032289931353406401 : Int) = (15447928322270025200647494137255976480553921 : Int) * 1074993313185343185198049 * 1074993313185343185198049 := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogP1 * (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (15447928322270025200647494137255976480553921) (1155610623393201338430398607592032289931353406401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1155610623393201338430398607592032289931353406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1155610623393201338430398607592032289931353406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15447928322270025200647494137255976480553921 : Int) * 1155610623393201338430398607592032289931353406401 = (15447928322270025200647494137255976480553921 : Int) * 1155610623393201338430398607592032289931353406401 := rfl
  have hBridge19 : (q11EdgeS003G022082P02LogP1 * (q11EdgeS003G022082P02LogY ^ 2)) = q11EdgeS003G022082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 1 q11EdgeS003G022082P02LogP1 q11EdgeS003G022082P02LogP2 q11EdgeS003G022082P02LogP1_exact hBridge19
theorem q11EdgeS003G022082P02LogP3_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P02LogP3 := by
  have hBridge1 : q11EdgeS003G022082P02LogP3 = N3.frac (60716309834823411608658699164990805632852897555817967531595095969) (1242273692793637362263727390849298854381756599994561271204575337969311649) := rfl
  have hBridge2 : q11EdgeS003G022082P02LogP2 = N3.frac (15447928322270025200647494137255976480553921) (1155610623393201338430398607592032289931353406401) := rfl
  have hBridge3 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt4 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge8 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge10 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge9.trans hBridge8
  have hInt11 : (1155610623393201338430398607592032289931353406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1242273692793637362263727390849298854381756599994561271204575337969311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15447928322270025200647494137255976480553921 : Int) * (3930385263847556357089 : Int) * (1242273692793637362263727390849298854381756599994561271204575337969311649 : Int) = (60716309834823411608658699164990805632852897555817967531595095969 : Int) * 1155610623393201338430398607592032289931353406401 * 1074993313185343185198049 := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogP2 * (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (60716309834823411608658699164990805632852897555817967531595095969) (1242273692793637362263727390849298854381756599994561271204575337969311649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1242273692793637362263727390849298854381756599994561271204575337969311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1242273692793637362263727390849298854381756599994561271204575337969311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60716309834823411608658699164990805632852897555817967531595095969 : Int) * 1242273692793637362263727390849298854381756599994561271204575337969311649 = (60716309834823411608658699164990805632852897555817967531595095969 : Int) * 1242273692793637362263727390849298854381756599994561271204575337969311649 := rfl
  have hBridge19 : (q11EdgeS003G022082P02LogP2 * (q11EdgeS003G022082P02LogY ^ 2)) = q11EdgeS003G022082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 2 q11EdgeS003G022082P02LogP2 q11EdgeS003G022082P02LogP3 q11EdgeS003G022082P02LogP2_exact hBridge19
theorem q11EdgeS003G022082P02LogP4_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P02LogP4 := by
  have hBridge1 : q11EdgeS003G022082P02LogP4 = N3.frac (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241) (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801) := rfl
  have hBridge2 : q11EdgeS003G022082P02LogP3 = N3.frac (60716309834823411608658699164990805632852897555817967531595095969) (1242273692793637362263727390849298854381756599994561271204575337969311649) := rfl
  have hBridge3 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt4 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge8 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge10 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge9.trans hBridge8
  have hInt11 : (1242273692793637362263727390849298854381756599994561271204575337969311649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60716309834823411608658699164990805632852897555817967531595095969 : Int) * (3930385263847556357089 : Int) * (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 : Int) = (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241 : Int) * 1242273692793637362263727390849298854381756599994561271204575337969311649 * 1074993313185343185198049 := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogP3 * (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241) (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241 : Int) * 1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 = (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241 : Int) * 1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 := rfl
  have hBridge19 : (q11EdgeS003G022082P02LogP3 * (q11EdgeS003G022082P02LogY ^ 2)) = q11EdgeS003G022082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 3 q11EdgeS003G022082P02LogP3 q11EdgeS003G022082P02LogP4 q11EdgeS003G022082P02LogP3_exact hBridge19
theorem q11EdgeS003G022082P02LogP5_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P02LogP5 := by
  have hBridge1 : q11EdgeS003G022082P02LogP5 = N3.frac (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449) (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249) := rfl
  have hBridge2 : q11EdgeS003G022082P02LogP4 = N3.frac (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241) (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801) := rfl
  have hBridge3 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt4 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge8 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge10 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge9.trans hBridge8
  have hInt11 : (1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238638489449992395573545228451475828343671590586595722567421040678319125895862988474241 : Int) * (3930385263847556357089 : Int) * (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 : Int) = (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449 : Int) * 1335435912899223416490580846658978789749666944906047965862913424876752666800481731392746267772801 * 1074993313185343185198049 := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogP4 * (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449) (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449 : Int) * 1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 = (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449 : Int) * 1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 := rfl
  have hBridge19 : (q11EdgeS003G022082P02LogP4 * (q11EdgeS003G022082P02LogY ^ 2)) = q11EdgeS003G022082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 4 q11EdgeS003G022082P02LogP4 q11EdgeS003G022082P02LogP5 q11EdgeS003G022082P02LogP4_exact hBridge19
theorem q11EdgeS003G022082P02LogP6_exact : (q11EdgeS003G022082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P02LogP6 := by
  have hBridge1 : q11EdgeS003G022082P02LogP6 = N3.frac (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961) (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201) := rfl
  have hBridge2 : q11EdgeS003G022082P02LogP5 = N3.frac (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449) (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249) := rfl
  have hBridge3 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hInt4 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge8 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge10 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge9.trans hBridge8
  have hInt11 : (1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (937941202321090655803785912600715148929795648630026339362385517411422099463107002414388079597475496274244449 : Int) * (3930385263847556357089 : Int) * (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 : Int) = (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961 : Int) * 1435584676554229561344994736797004665422039693590753691149122450967938507102534679031325447099283163866188799297320465249 * 1074993313185343185198049 := rfl
  have hBridge15 : (q11EdgeS003G022082P02LogP5 * (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961) (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961 : Int) * 1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 = (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961 : Int) * 1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 := rfl
  have hBridge19 : (q11EdgeS003G022082P02LogP5 * (q11EdgeS003G022082P02LogY ^ 2)) = q11EdgeS003G022082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02LogY ^ 2) 5 q11EdgeS003G022082P02LogP5 q11EdgeS003G022082P02LogP6 q11EdgeS003G022082P02LogP5_exact hBridge19
def q11EdgeS003G022082P02LogPositive : QI := ⟨((1391117168339 : Rat) / 1099511627776), ((1391117168341 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P02LogPositive_exact : logPos q11EdgeS003G022082P02LogArgument q11EdgeS003G022082P02LogK = q11EdgeS003G022082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P02LogArgument q11EdgeS003G022082P02LogK q11EdgeS003G022082P02LogDown q11EdgeS003G022082P02LogUp q11EdgeS003G022082P02LogY q11EdgeS003G022082P02LogH0 q11EdgeS003G022082P02LogP6 q11EdgeS003G022082P02LogPositive
    q11EdgeS003G022082P02LogDown_exact q11EdgeS003G022082P02LogUp_exact q11EdgeS003G022082P02LogY_exact q11EdgeS003G022082P02LogH0_exact q11EdgeS003G022082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P02LogDown = N3.frac (487063029105) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082P02LogUp = N3.frac (974126058211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P02LogY = N3.frac (-62692784783) (1036818842993) := rfl
  have hBridge7 : q11EdgeS003G022082P02LogH0 = N3.frac (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332) (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785) := rfl
  have hBridge8 : q11EdgeS003G022082P02LogP6 = N3.frac (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961) (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (487063029105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487063029104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1036818842993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036818842992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62692784783 : Int) * 1 < (0 : Int) * 1036818842993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62692784782 rfl
  have hBridge16 : q11EdgeS003G022082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082P02LogY) = N3.frac (62692784783) (1036818842993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62692784783) (1036818842993))
  have hInt18 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62692784783 : Int) * (4980376576311407403505026297173049536815945324394583574978339965388715165834586075031895325442714517562240008186975809316332 : Int) * (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) = (-312233676836985440335773453507425395919399895304964747837023811336722388828555859379863303498563845444839186640658232437096048442975956 : Int) * 1036818842993 * 4974300904260405430060406763001621165687367538291961539831709292603906927110282662843542674199016162796344189565215412087785 := rfl
  have hBridge22 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0) = N3.frac (-312233676836985440335773453507425395919399895304964747837023811336722388828555859379863303498563845444839186640658232437096048442975956) (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-312233676836985440335773453507425395919399895304964747837023811336722388828555859379863303498563845444839186640658232437096048442975956 : Int) * (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) = (-624467353673970880671546907014850791838799790609929495674047622673444777657111718759726606997127690889678373281316464874192096885951912 : Int) * 1 * 5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) = N3.frac (-624467353673970880671546907014850791838799790609929495674047622673444777657111718759726606997127690889678373281316464874192096885951912) (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1600064383684972229626033938002507232820127370473758179298946884022511874278725334307324631020381689518670458270125810785455646926905188809775215714834748593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62692784783 : Int) * (3686470279958274136261145877999231587872838512420095360493825831890584843772353270341475520932534150902644685912296104290320048961 : Int) * (1600064383684972229626033938002507232820127370473758179298946884022511874278725334307324631020381689518670458270125810785455646926905188809775215714834748593 : Int) = (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * 1036818842993 * 1543243927807140496886864469804697872479503399207719359604077835552744115326224393391554325536233112034041312320520876154349842443966498887099201 := rfl
  have hBridge32 : ((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) = N3.frac (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463) (1600064383684972229626033938002507232820127370473758179298946884022511874278725334307324631020381689518670458270125810785455646926905188809775215714834748593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1036818842993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62692784783 : Int) * (-62692784783 : Int) * (1074993313185343185198049 : Int) = (3930385263847556357089 : Int) * 1036818842993 * 1036818842993 := rfl
  have hBridge37 : (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) = N3.frac (3930385263847556357089) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082P02LogY ^ 2) = (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogY) := pow_two q11EdgeS003G022082P02LogY
  have hBridge39 : (q11EdgeS003G022082P02LogY ^ 2) = N3.frac (3930385263847556357089) (1074993313185343185198049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1074993313185343185198049 - (3930385263847556357089 : Int) * 1) * (1074993313185343185198049 : Int) = (1071062927921495628840960 : Int) * 1 * 1074993313185343185198049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2)) = N3.frac (1071062927921495628840960) (1074993313185343185198049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1600064383684972229626033938002507232820127370473758179298946884022511874278725334307324631020381689518670458270125810785455646926905188809775215714834748593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1074993313185343185198049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1594214236155953644699149368165855140656693574505366949754656386636552070105451667025475788097282951308080428282926826733368731691911623480369271540516126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1071062927921495628840960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * 1074993313185343185198049 * (1594214236155953644699149368165855140656693574505366949754656386636552070105451667025475788097282951308080428282926826733368731691911623480369271540516126720 : Int) = (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * 1600064383684972229626033938002507232820127370473758179298946884022511874278725334307324631020381689518670458270125810785455646926905188809775215714834748593 * (1071062927921495628840960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))) = N3.frac (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463) (1594214236155953644699149368165855140656693574505366949754656386636552070105451667025475788097282951308080428282926826733368731691911623480369271540516126720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1594214236155953644699149368165855140656693574505366949754656386636552070105451667025475788097282951308080428282926826733368731691911623480369271540516126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * (797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 : Int) = (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * 1 * 1594214236155953644699149368165855140656693574505366949754656386636552070105451667025475788097282951308080428282926826733368731691911623480369271540516126720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2)))) = N3.frac (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463) (797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G022082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G022082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((974126058211 : Int) * 549755813888 - (487063029105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G022082P02LogUp - q11EdgeS003G022082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (974126058210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (487063029105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (974126058210 : Int) = (1 : Int) * 1099511627776 * (487063029105 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082P02LogUp - q11EdgeS003G022082P02LogDown) / q11EdgeS003G022082P02LogDown) = N3.frac (1) (974126058210) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20459082697334738440305750224795140971760900872818875855184756961835751566353296393493605947248464541787032162964227609744898723379532501331405651436623626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-624467353673970880671546907014850791838799790609929495674047622673444777657111718759726606997127690889678373281316464874192096885951912 : Int) * 797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 - (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * 5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505) * (20459082697334738440305750224795140971760900872818875855184756961835751566353296393493605947248464541787032162964227609744898723379532501331405651436623626240 : Int) = (-2477199378583085161321628396493731334114672230297500797695629701395963365996070786745049595935270548782390964582802258901307028443635783639494535771412873793 : Int) * 5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 * 797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) = N3.frac (-2477199378583085161321628396493731334114672230297500797695629701395963365996070786745049595935270548782390964582802258901307028443635783639494535771412873793) (20459082697334738440305750224795140971760900872818875855184756961835751566353296393493605947248464541787032162964227609744898723379532501331405651436623626240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20459082697334738440305750224795140971760900872818875855184756961835751566353296393493605947248464541787032162964227609744898723379532501331405651436623626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1951130170567964405088973066787256333519067847520721040266490646537375599513368262624130816197248892000869003578589211439599869096711397297993245261824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2477199378583085161321628396493731334114672230297500797695629701395963365996070786745049595935270548782390964582802258901307028443635783639494535771412873793 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 20459082697334738440305750224795140971760900872818875855184756961835751566353296393493605947248464541787032162964227609744898723379532501331405651436623626240) * (1951130170567964405088973066787256333519067847520721040266490646537375599513368262624130816197248892000869003578589211439599869096711397297993245261824000000000000000000000 : Int) = (2468596610872038321804391095167926725183186431117245435622562145636248847789268428160892003591833887066190887387399011560687780783715585955914196629805389462729009658952591 : Int) * 20459082697334738440305750224795140971760900872818875855184756961835751566353296393493605947248464541787032162964227609744898723379532501331405651436623626240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogK : Rat) * L2.lo)) = N3.frac (2468596610872038321804391095167926725183186431117245435622562145636248847789268428160892003591833887066190887387399011560687780783715585955914196629805389462729009658952591) (1951130170567964405088973066787256333519067847520721040266490646537375599513368262624130816197248892000869003578589211439599869096711397297993245261824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (61377248092004215320917250674385422915282702618456627565554270885507254699059889180480817841745393625361096488892682829234696170138597503994216954309870878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-624467353673970880671546907014850791838799790609929495674047622673444777657111718759726606997127690889678373281316464874192096885951912 : Int) * 797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 + (231115087870349838644735234814373400577887217630466910919776223479002373614621821422964341752486174985337148479418211679642357779701995760463 : Int) * 5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505) * (61377248092004215320917250674385422915282702618456627565554270885507254699059889180480817841745393625361096488892682829234696170138597503994216954309870878720 : Int) = (-7431598135749219892241353155606042713117855277388813398455374012283608452449796593869612136045312509838543010877459034783055254926308685995385533206891510077 : Int) * 5157448908254307222376325522114293216791276362607818187160767512691109272397941255402629026844245090929412114115204907279668950248140505 * 797107118077976822349574684082927570328346787252683474877328193318276035052725833512737894048641475654040214141463413366684365845955811740184635770258063360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) = N3.frac (-7431598135749219892241353155606042713117855277388813398455374012283608452449796593869612136045312509838543010877459034783055254926308685995385533206891510077) (61377248092004215320917250674385422915282702618456627565554270885507254699059889180480817841745393625361096488892682829234696170138597503994216954309870878720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (61377248092004215320917250674385422915282702618456627565554270885507254699059889180480817841745393625361096488892682829234696170138597503994216954309870878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (974126058210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12275449618400843064183450134877084583056540523691325513110854177101450939811977836096163568349078725072219297778536565846939234027719500798843390861974175744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7431598135749219892241353155606042713117855277388813398455374012283608452449796593869612136045312509838543010877459034783055254926308685995385533206891510077 : Int) * 974126058210 + (1 : Int) * 61377248092004215320917250674385422915282702618456627565554270885507254699059889180480817841745393625361096488892682829234696170138597503994216954309870878720) * (12275449618400843064183450134877084583056540523691325513110854177101450939811977836096163568349078725072219297778536565846939234027719500798843390861974175744 : Int) = (-1486319627137242478349856747973123682877647634100185054070880147800568372908438207008639433038931458421985529463612484631487623399495399511171021917445616089 : Int) * 61377248092004215320917250674385422915282702618456627565554270885507254699059889180480817841745393625361096488892682829234696170138597503994216954309870878720 * 974126058210 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogUp - q11EdgeS003G022082P02LogDown) / q11EdgeS003G022082P02LogDown)) = N3.frac (-1486319627137242478349856747973123682877647634100185054070880147800568372908438207008639433038931458421985529463612484631487623399495399511171021917445616089) (12275449618400843064183450134877084583056540523691325513110854177101450939811977836096163568349078725072219297778536565846939234027719500798843390861974175744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12275449618400843064183450134877084583056540523691325513110854177101450939811977836096163568349078725072219297778536565846939234027719500798843390861974175744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5853390511703893215266919200361769000557203542562163120799471939612126798540104787872392448591746676002607010735767634318799607290134191893979735785472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1486319627137242478349856747973123682877647634100185054070880147800568372908438207008639433038931458421985529463612484631487623399495399511171021917445616089 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 12275449618400843064183450134877084583056540523691325513110854177101450939811977836096163568349078725072219297778536565846939234027719500798843390861974175744) * (5853390511703893215266919200361769000557203542562163120799471939612126798540104787872392448591746676002607010735767634318799607290134191893979735785472000000000000000000000 : Int) = (7405789832622127223212165055847521022049728381881356283728024053869459118190911083868029683948383181717658248911639625471591727638547548942600100462544652727137036788272467 : Int) * 12275449618400843064183450134877084583056540523691325513110854177101450939811977836096163568349078725072219297778536565846939234027719500798843390861974175744 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogUp - q11EdgeS003G022082P02LogDown) / q11EdgeS003G022082P02LogDown)) + ((q11EdgeS003G022082P02LogK : Rat) * L2.hi)) = N3.frac (7405789832622127223212165055847521022049728381881356283728024053869459118190911083868029683948383181717658248911639625471591727638547548942600100462544652727137036788272467) (5853390511703893215266919200361769000557203542562163120799471939612126798540104787872392448591746676002607010735767634318799607290134191893979735785472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1951130170567964405088973066787256333519067847520721040266490646537375599513368262624130816197248892000869003578589211439599869096711397297993245261824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1391117168339 : Int) * 1951130170567964405088973066787256333519067847520721040266490646537375599513368262624130816197248892000869003578589211439599869096711397297993245261824000000000000000000000 ≤ (2468596610872038321804391095167926725183186431117245435622562145636248847789268428160892003591833887066190887387399011560687780783715585955914196629805389462729009658952591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 934991495480432490081682857269289558353352063610654540327866499873624593594334373973561146890779461733513645554148430603944161516484194846925508072475493291389941622767616 rfl
  have hInt115 : (2468596610872038321804391095167926725183186431117245435622562145636248847789268428160892003591833887066190887387399011560687780783715585955914196629805389462729009658952591 : Int) * 1099511627776 < ((1391117168339 : Int)+1) * 1951130170567964405088973066787256333519067847520721040266490646537375599513368262624130816197248892000869003578589211439599869096711397297993245261824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016138675087531915007290209517966775165715783910066499938624146663751005919033888650569669306469430267355358024440780835655707580227202451067737189348506708610058377232383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogK : Rat) * L2.lo))) = N3.frac (1391117168339) 1099511627776 := root129_rdn_cert (1391117168339 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5853390511703893215266919200361769000557203542562163120799471939612126798540104787872392448591746676002607010735767634318799607290134191893979735785472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1391117168341 : Int)-1) * 5853390511703893215266919200361769000557203542562163120799471939612126798540104787872392448591746676002607010735767634318799607290134191893979735785472000000000000000000000 < (7405789832622127223212165055847521022049728381881356283728024053869459118190911083868029683948383181717658248911639625471591727638547548942600100462544652727137036788272467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3562131333915796677252590559947166862943563796667067537581996544633999720298815817823954278410329671137613585583697580199966256085992510166427288742600887290655258173243391 rfl
  have hInt119 : (7405789832622127223212165055847521022049728381881356283728024053869459118190911083868029683948383181717658248911639625471591727638547548942600100462544652727137036788272467 : Int) * 1099511627776 ≤ (1391117168341 : Int) * 5853390511703893215266919200361769000557203542562163120799471939612126798540104787872392448591746676002607010735767634318799607290134191893979735785472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2291259177788096538014328640414602137613639745895095583217475394978127078241288970048438170181417004864993425152070054118833351204141681727552447042871112709344741826756608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogUp - q11EdgeS003G022082P02LogDown) / q11EdgeS003G022082P02LogDown)) + ((q11EdgeS003G022082P02LogK : Rat) * L2.hi))) = N3.frac (1391117168341) 1099511627776 := root129_rup_cert (1391117168341 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082P02LogPositive.lo = N3.frac (1391117168339) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082P02LogPositive.hi = N3.frac (1391117168341) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1391117168339 : Int) * 1099511627776 = (1391117168339 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogK : Rat) * L2.lo))) = q11EdgeS003G022082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1391117168341 : Int) * 1099511627776 = (1391117168341 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082P02LogY * q11EdgeS003G022082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P02LogY) * q11EdgeS003G022082P02LogP6) / ((1 : Rat) - (q11EdgeS003G022082P02LogY ^ 2))))) + ((q11EdgeS003G022082P02LogUp - q11EdgeS003G022082P02LogDown) / q11EdgeS003G022082P02LogDown)) + ((q11EdgeS003G022082P02LogK : Rat) * L2.hi))) = q11EdgeS003G022082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082P02LogValue : QI := ⟨((1391117168339 : Rat) / 1099511627776), ((1391117168341 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P02LogValue_exact : logI q11EdgeS003G022082P02LogArgument = q11EdgeS003G022082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P02LogArgument q11EdgeS003G022082P02LogK q11EdgeS003G022082P02LogPositive q11EdgeS003G022082P02LogValue q11EdgeS003G022082P02LogK_exact q11EdgeS003G022082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P02LogArgument = N3.frac (92289669563888834035644443324769743896706441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (92289669563888834035644443324769743896706441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92289669563888834035644443324769743896706440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P02LogPositive.lo = N3.frac (1391117168339) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082P02LogPositive.hi = N3.frac (1391117168341) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082P02LogValue.lo = N3.frac (1391117168339) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082P02LogValue.hi = N3.frac (1391117168341) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1391117168339 : Int) * 1099511627776 = (1391117168339 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082P02LogPositive.lo = q11EdgeS003G022082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1391117168341 : Int) * 1099511627776 = (1391117168341 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082P02LogPositive.hi = q11EdgeS003G022082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P02AtanMagnitude : Rat := ((9464927678510428663229 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082P02AtanReduced : Rat := ((1644631753450000000000 : Rat) / 9464927678510428663229)
def q11EdgeS003G022082P02AtanRatio : Rat := ((-169788274394731097837 : Rat) / 2323784851028924391348)
def q11EdgeS003G022082P02AtanDown : Rat := ((-20084064783 : Rat) / 274877906944)
def q11EdgeS003G022082P02AtanUp : Rat := ((-80336259131 : Rat) / 1099511627776)
def q11EdgeS003G022082P02AtanIndex : Nat := 1
theorem q11EdgeS003G022082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P02AtanArgument = q11EdgeS003G022082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P02AtanArgument = N3.frac (9464927678510428663229) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (9464927678510428663229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9464927678510428663229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P02AtanMagnitude = N3.frac (9464927678510428663229) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9464927678510428663229 : Int) * 1644631753450000000000 = (9464927678510428663229 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P02AtanArgument = q11EdgeS003G022082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P02AtanMagnitude = q11EdgeS003G022082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P02AtanMagnitude = N3.frac (9464927678510428663229) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (9464927678510428663229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7820295925060428663228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (9464927678510428663229 : Int) = (1644631753450000000000 : Int) * 1 * (9464927678510428663229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P02AtanMagnitude) = N3.frac (1644631753450000000000) (9464927678510428663229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P02AtanReduced = N3.frac (1644631753450000000000) (9464927678510428663229) := rfl
  have hInt14 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 9464927678510428663229 = (1644631753450000000000 : Int) * 9464927678510428663229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P02AtanMagnitude) = q11EdgeS003G022082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P02AtanIndex_exact : atIdx q11EdgeS003G022082P02AtanReduced = q11EdgeS003G022082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P02AtanReduced = N3.frac (1644631753450000000000) (9464927678510428663229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9464927678510428663229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9464927678510428663228 rfl
  have hInt12 : (1 : Int) * 9464927678510428663229 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3692126349089571336771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9464927678510428663229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9464927678510428663228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1644631753450000000000 : Int) * 8 < (3 : Int) * 9464927678510428663229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15237729007931285989686 rfl
  have hBridge25 : q11EdgeS003G022082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P02AtanIndex]
theorem q11EdgeS003G022082P02AtanRatio_exact : (q11EdgeS003G022082P02AtanReduced - (q11EdgeS003G022082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P02AtanReduced * ((q11EdgeS003G022082P02AtanIndex : Rat) / 4)) = q11EdgeS003G022082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P02AtanReduced = N3.frac (1644631753450000000000) (9464927678510428663229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37859710714041714652916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 4 - (1 : Int) * 9464927678510428663229) * (37859710714041714652916 : Int) = (-2886400664710428663229 : Int) * 9464927678510428663229 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P02AtanReduced - ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2886400664710428663229) (37859710714041714652916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (1 : Int) * (9464927678510428663229 : Int) = (411157938362500000000 : Int) * 9464927678510428663229 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P02AtanReduced * ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (411157938362500000000) (9464927678510428663229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9464927678510428663229 + (411157938362500000000 : Int) * 1) * (9464927678510428663229 : Int) = (9876085616872928663229 : Int) * 1 * 9464927678510428663229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P02AtanReduced * ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9876085616872928663229) (9464927678510428663229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37859710714041714652916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9464927678510428663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2323784851028924391348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9876085616872928663229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2886400664710428663229 : Int) * 9464927678510428663229 * (2323784851028924391348 : Int) = (-169788274394731097837 : Int) * 37859710714041714652916 * (9876085616872928663229 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P02AtanReduced - ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P02AtanReduced * ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-169788274394731097837) (2323784851028924391348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P02AtanRatio = N3.frac (-169788274394731097837) (2323784851028924391348) := rfl
  have hInt35 : (2323784851028924391348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2323784851028924391348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-169788274394731097837 : Int) * 2323784851028924391348 = (-169788274394731097837 : Int) * 2323784851028924391348 := rfl
  have hBridge38 : ((q11EdgeS003G022082P02AtanReduced - ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P02AtanReduced * ((q11EdgeS003G022082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P02AtanDown_exact : rdn q11EdgeS003G022082P02AtanRatio = q11EdgeS003G022082P02AtanDown := by
  have hBridge1 : q11EdgeS003G022082P02AtanRatio = N3.frac (-169788274394731097837) (2323784851028924391348) := rfl
  have hInt2 : 0 < (2323784851028924391348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-80336259132 : Int) * 2323784851028924391348 ≤ (-169788274394731097837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2246756190000924069424 rfl
  have hInt4 : (-169788274394731097837 : Int) * 1099511627776 < ((-80336259132 : Int)+1) * 2323784851028924391348 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77028661028000321923 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P02AtanRatio) = N3.frac (-80336259132) 1099511627776 := root129_rdn_cert (-80336259132 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80336259132 : Int) * 274877906944 = (-20084064783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P02AtanRatio) = q11EdgeS003G022082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P02AtanUp_exact : rup q11EdgeS003G022082P02AtanRatio = q11EdgeS003G022082P02AtanUp := by
  have hBridge1 : q11EdgeS003G022082P02AtanRatio = N3.frac (-169788274394731097837) (2323784851028924391348) := rfl
  have hInt2 : 0 < (2323784851028924391348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-80336259131 : Int)-1) * 2323784851028924391348 < (-169788274394731097837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2246756190000924069423 rfl
  have hInt4 : (-169788274394731097837 : Int) * 1099511627776 ≤ (-80336259131 : Int) * 2323784851028924391348 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77028661028000321924 rfl
  have hBridge5 : (rup q11EdgeS003G022082P02AtanRatio) = N3.frac (-80336259131) 1099511627776 := root129_rup_cert (-80336259131 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P02AtanUp = N3.frac (-80336259131) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80336259131 : Int) * 1099511627776 = (-80336259131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P02AtanRatio) = q11EdgeS003G022082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P02AtanH0 : Rat := ((946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G022082P02AtanH1 : Rat := ((12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G022082P02AtanH2 : Rat := ((33088522047186077843757488364143332592335709626529317436040591124997117 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G022082P02AtanH3 : Rat := ((62539283348154346256661432125958467517510430791 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G022082P02AtanH4 : Rat := ((827506174061187890076695 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G022082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P02AtanP1 : Rat := ((403369658207740837089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G022082P02AtanP2 : Rat := ((162707081162629664861603546518438437993921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G022082P02AtanP3 : Rat := ((65631099716549075536912189813582653516253672530988770433335969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G022082P02AtanP4 : Rat := ((26473594260462557133727971959523149133745460633625321930393334077308669470832954241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G022082P02AtanP5 : Rat := ((10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G022082P02AtanP6 : Rat := ((4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G022082P02AtanH6_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 6 0 = q11EdgeS003G022082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P02AtanH5_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 5 1 = q11EdgeS003G022082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-403369658207740837089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH6)) = q11EdgeS003G022082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P02AtanDown ^ 2) 5 0 q11EdgeS003G022082P02AtanH6 q11EdgeS003G022082P02AtanH5 q11EdgeS003G022082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a4a68b1a0dc35fa : q11EdgeS003G022082P02AtanH4 = N3.frac (827506174061187890076695) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanH4_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 4 2 = q11EdgeS003G022082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH4 = N3.frac (827506174061187890076695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a4a68b1a0dc35fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-403369658207740837089 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-403369658207740837089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH5) = N3.frac (-403369658207740837089) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-403369658207740837089 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827506174061187890076695 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH5)) = N3.frac (827506174061187890076695) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827506174061187890076695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827506174061187890076695 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH5)) = q11EdgeS003G022082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P02AtanDown ^ 2) 4 1 q11EdgeS003G022082P02AtanH5 q11EdgeS003G022082P02AtanH4 q11EdgeS003G022082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b181f02fb28b9d6 : q11EdgeS003G022082P02AtanH3 = N3.frac (62539283348154346256661432125958467517510430791) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanH3_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 3 3 = q11EdgeS003G022082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH3 = N3.frac (62539283348154346256661432125958467517510430791) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3b181f02fb28b9d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P02AtanH4 = N3.frac (827506174061187890076695) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a4a68b1a0dc35fa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-403369658207740837089 : Int) * (827506174061187890076695 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-37087875843984072843307218545616926190060095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH4) = N3.frac (-37087875843984072843307218545616926190060095) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-37087875843984072843307218545616926190060095 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62539283348154346256661432125958467517510430791 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH4)) = N3.frac (62539283348154346256661432125958467517510430791) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62539283348154346256661432125958467517510430791 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62539283348154346256661432125958467517510430791 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH4)) = q11EdgeS003G022082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P02AtanDown ^ 2) 3 2 q11EdgeS003G022082P02AtanH4 q11EdgeS003G022082P02AtanH3 q11EdgeS003G022082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44109f28ee97517d : q11EdgeS003G022082P02AtanH2 = N3.frac (33088522047186077843757488364143332592335709626529317436040591124997117) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanH2_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 2 4 = q11EdgeS003G022082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH2 = N3.frac (33088522047186077843757488364143332592335709626529317436040591124997117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_44109f28ee97517d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P02AtanH3 = N3.frac (62539283348154346256661432125958467517510430791) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3b181f02fb28b9d6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-403369658207740837089 : Int) * (62539283348154346256661432125958467517510430791 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-25226449348702076654454844612970479517050460408133572135811340407399 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH3) = N3.frac (-25226449348702076654454844612970479517050460408133572135811340407399) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-25226449348702076654454844612970479517050460408133572135811340407399 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33088522047186077843757488364143332592335709626529317436040591124997117 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH3)) = N3.frac (33088522047186077843757488364143332592335709626529317436040591124997117) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33088522047186077843757488364143332592335709626529317436040591124997117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33088522047186077843757488364143332592335709626529317436040591124997117 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH3)) = q11EdgeS003G022082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P02AtanDown ^ 2) 2 3 q11EdgeS003G022082P02AtanH3 q11EdgeS003G022082P02AtanH2 q11EdgeS003G022082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac41204f4b75cccd : q11EdgeS003G022082P02AtanH1 = N3.frac (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanH1_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 1 5 = q11EdgeS003G022082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH1 = N3.frac (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ac41204f4b75cccd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P02AtanH2 = N3.frac (33088522047186077843757488364143332592335709626529317436040591124997117) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_44109f28ee97517d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-403369658207740837089 : Int) * (33088522047186077843757488364143332592335709626529317436040591124997117 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-13346905828772745350318103284592372316630021778350395204671166082170797953365271318291672413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH2) = N3.frac (-13346905828772745350318103284592372316630021778350395204671166082170797953365271318291672413) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-13346905828772745350318103284592372316630021778350395204671166082170797953365271318291672413 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH2)) = N3.frac (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH2)) = q11EdgeS003G022082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P02AtanDown ^ 2) 1 4 q11EdgeS003G022082P02AtanH2 q11EdgeS003G022082P02AtanH1 q11EdgeS003G022082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0fec522bf22f7f34 : q11EdgeS003G022082P02AtanH0 = N3.frac (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanH0_exact : hsum (-q11EdgeS003G022082P02AtanDown ^ 2) 0 6 = q11EdgeS003G022082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge8 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (-403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P02AtanH0 = N3.frac (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0fec522bf22f7f34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P02AtanH1 = N3.frac (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ac41204f4b75cccd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-403369658207740837089 : Int) * (12508100896734116055362671130747992355127155239647116118304611669776476412682058296134852818921 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1681796127847859020288388845193935642886285751363217686615454350813976870265690656379804303166350358949486625920323 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH1) = N3.frac (-1681796127847859020288388845193935642886285751363217686615454350813976870265690656379804303166350358949486625920323) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1681796127847859020288388845193935642886285751363217686615454350813976870265690656379804303166350358949486625920323 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH1)) = N3.frac (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P02AtanDown ^ 2)) * q11EdgeS003G022082P02AtanH1)) = q11EdgeS003G022082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P02AtanDown ^ 2) 0 5 q11EdgeS003G022082P02AtanH1 q11EdgeS003G022082P02AtanH0 q11EdgeS003G022082P02AtanH1_exact hBridge33
theorem q11EdgeS003G022082P02AtanP0_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e35564c98ec4ba02 : q11EdgeS003G022082P02AtanP1 = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanP1_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP1 = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e35564c98ec4ba02
  have hBridge2 : q11EdgeS003G022082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge10 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (403369658207740837089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02AtanP0 * (q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403369658207740837089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (403369658207740837089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P02AtanP0 * (q11EdgeS003G022082P02AtanDown ^ 2)) = q11EdgeS003G022082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02AtanDown ^ 2) 0 q11EdgeS003G022082P02AtanP0 q11EdgeS003G022082P02AtanP1 q11EdgeS003G022082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e6c4e8c2bf5f915b : q11EdgeS003G022082P02AtanP2 = N3.frac (162707081162629664861603546518438437993921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanP2_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP2 = N3.frac (162707081162629664861603546518438437993921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e6c4e8c2bf5f915b
  have hBridge2 : q11EdgeS003G022082P02AtanP1 = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e35564c98ec4ba02
  have hBridge3 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge10 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403369658207740837089 : Int) * (403369658207740837089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (162707081162629664861603546518438437993921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02AtanP1 * (q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (162707081162629664861603546518438437993921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162707081162629664861603546518438437993921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (162707081162629664861603546518438437993921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P02AtanP1 * (q11EdgeS003G022082P02AtanDown ^ 2)) = q11EdgeS003G022082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02AtanDown ^ 2) 1 q11EdgeS003G022082P02AtanP1 q11EdgeS003G022082P02AtanP2 q11EdgeS003G022082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dce831674394fbba : q11EdgeS003G022082P02AtanP3 = N3.frac (65631099716549075536912189813582653516253672530988770433335969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanP3_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP3 = N3.frac (65631099716549075536912189813582653516253672530988770433335969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dce831674394fbba
  have hBridge2 : q11EdgeS003G022082P02AtanP2 = N3.frac (162707081162629664861603546518438437993921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e6c4e8c2bf5f915b
  have hBridge3 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge10 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162707081162629664861603546518438437993921 : Int) * (403369658207740837089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (65631099716549075536912189813582653516253672530988770433335969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02AtanP2 * (q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (65631099716549075536912189813582653516253672530988770433335969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65631099716549075536912189813582653516253672530988770433335969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (65631099716549075536912189813582653516253672530988770433335969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P02AtanP2 * (q11EdgeS003G022082P02AtanDown ^ 2)) = q11EdgeS003G022082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02AtanDown ^ 2) 2 q11EdgeS003G022082P02AtanP2 q11EdgeS003G022082P02AtanP3 q11EdgeS003G022082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7ba0c869847a9f9 : q11EdgeS003G022082P02AtanP4 = N3.frac (26473594260462557133727971959523149133745460633625321930393334077308669470832954241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanP4_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP4 = N3.frac (26473594260462557133727971959523149133745460633625321930393334077308669470832954241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f7ba0c869847a9f9
  have hBridge2 : q11EdgeS003G022082P02AtanP3 = N3.frac (65631099716549075536912189813582653516253672530988770433335969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dce831674394fbba
  have hBridge3 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge10 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65631099716549075536912189813582653516253672530988770433335969 : Int) * (403369658207740837089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (26473594260462557133727971959523149133745460633625321930393334077308669470832954241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02AtanP3 * (q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (26473594260462557133727971959523149133745460633625321930393334077308669470832954241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26473594260462557133727971959523149133745460633625321930393334077308669470832954241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (26473594260462557133727971959523149133745460633625321930393334077308669470832954241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P02AtanP3 * (q11EdgeS003G022082P02AtanDown ^ 2)) = q11EdgeS003G022082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02AtanDown ^ 2) 3 q11EdgeS003G022082P02AtanP3 q11EdgeS003G022082P02AtanP4 q11EdgeS003G022082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de8d1494e33a9c41 : q11EdgeS003G022082P02AtanP5 = N3.frac (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanP5_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP5 = N3.frac (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_de8d1494e33a9c41
  have hBridge2 : q11EdgeS003G022082P02AtanP4 = N3.frac (26473594260462557133727971959523149133745460633625321930393334077308669470832954241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f7ba0c869847a9f9
  have hBridge3 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge10 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26473594260462557133727971959523149133745460633625321930393334077308669470832954241 : Int) * (403369658207740837089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02AtanP4 * (q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P02AtanP4 * (q11EdgeS003G022082P02AtanDown ^ 2)) = q11EdgeS003G022082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02AtanDown ^ 2) 4 q11EdgeS003G022082P02AtanP4 q11EdgeS003G022082P02AtanP5 q11EdgeS003G022082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_63884db4d5dfc16c : q11EdgeS003G022082P02AtanP6 = N3.frac (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanP6_exact : (q11EdgeS003G022082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P02AtanP6 = N3.frac (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_63884db4d5dfc16c
  have hBridge2 : q11EdgeS003G022082P02AtanP5 = N3.frac (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_de8d1494e33a9c41
  have hBridge3 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20084064783 : Int) * (-20084064783 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (403369658207740837089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P02AtanDown ^ 2) = (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanDown) := pow_two q11EdgeS003G022082P02AtanDown
  have hBridge10 : (q11EdgeS003G022082P02AtanDown ^ 2) = N3.frac (403369658207740837089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10678644668373191225260349829648579919247561341155576617085879690850764177130662163429476162112172644449 : Int) * (403369658207740837089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P02AtanP5 * (q11EdgeS003G022082P02AtanDown ^ 2)) = N3.frac (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P02AtanP5 * (q11EdgeS003G022082P02AtanDown ^ 2)) = q11EdgeS003G022082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P02AtanDown ^ 2) 5 q11EdgeS003G022082P02AtanP5 q11EdgeS003G022082P02AtanP6 q11EdgeS003G022082P02AtanP5_exact hBridge19
def q11EdgeS003G022082P02AtanSeries : QI := ⟨((-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583 : Rat) / (5005 * 2 ^ 494)), ((-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G022082P02AtanShifted : QI := ⟨((4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049 : Rat) / (477313995361328125 * 2 ^ 494)), ((4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G022082P02AtanPositive : QI := ⟨((34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577 : Rat) / (477313995361328125 * 2 ^ 494)), ((34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G022082P02AtanValue : QI := ⟨((1537945693033 : Rat) / 1099511627776), ((1537945693035 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_734b61e560193448 : q11EdgeS003G022082P02AtanSeries.lo = N3.frac (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a832d9ed61134798 : q11EdgeS003G022082P02AtanSeries.hi = N3.frac (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanSeries_exact : atser q11EdgeS003G022082P02AtanRatio = q11EdgeS003G022082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P02AtanRatio q11EdgeS003G022082P02AtanDown q11EdgeS003G022082P02AtanUp q11EdgeS003G022082P02AtanH0 q11EdgeS003G022082P02AtanP6 q11EdgeS003G022082P02AtanSeries
    q11EdgeS003G022082P02AtanDown_exact q11EdgeS003G022082P02AtanUp_exact q11EdgeS003G022082P02AtanH0_exact q11EdgeS003G022082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P02AtanDown = N3.frac (-20084064783) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G022082P02AtanUp = N3.frac (-80336259131) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P02AtanH0 = N3.frac (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0fec522bf22f7f34
  have hBridge7 : q11EdgeS003G022082P02AtanP6 = N3.frac (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_63884db4d5dfc16c
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20084064783 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20084064782 rfl
  have hBridge11 : q11EdgeS003G022082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-20084064783 : Int) * (946428977972894297025176013564511771541844940444211592760890355688848703256385939680775977455001932247959999390837437 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-19008140906116089079464879238407341169412509579222322426369335732414749946886798270999035070916406274658205447358219621329681171 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanH0) = N3.frac (-19008140906116089079464879238407341169412509579222322426369335732414749946886798270999035070916406274658205447358219621329681171) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P02AtanDown) = N3.frac (20084064783) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20084064783) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20084064783 : Int) * (4307441250003608143285701820727560577784730978640550680860263240541513941947128902908545934590038738162302539916322029168961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) = N3.frac (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) / (13 : Rat)) = N3.frac (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-19008140906116089079464879238407341169412509579222322426369335732414749946886798270999035070916406274658205447358219621329681171 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanH0) - (((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) / (13 : Rat))) = N3.frac (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-19008140906116089079464879238407341169412509579222322426369335732414749946886798270999035070916406274658205447358219621329681171 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (86510929114038964933496381845113378837785447603243809145192285093469278010963838046866953674637618563731258580124855032919428376800463 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18670788763474828552343561694084225144904041831910754065333309540946890837135832195672193181675156427534272013028419487044110245436306656373418175569073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanH0) + (((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) / (13 : Rat))) = N3.frac (-18670788763474828552343561694084225144904041831910754065333309540946890837135832195672193181675156427534272013028419487044110245436306656373418175569073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-80336259131 : Int) * 274877906944 - (-20084064783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G022082P02AtanUp - q11EdgeS003G022082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-18670788763474828552343561694084225144904041831910754065333309540946890837135832195672193181675156427534272013028419487044110245436306656373418175569073 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanH0) + (((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P02AtanUp - q11EdgeS003G022082P02AtanDown)) = N3.frac (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P02AtanSeries.lo = N3.frac (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_734b61e560193448
  have hBridge53 : q11EdgeS003G022082P02AtanSeries.hi = N3.frac (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a832d9ed61134798
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanH0) - (((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) / (13 : Rat))) = q11EdgeS003G022082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P02AtanDown * q11EdgeS003G022082P02AtanH0) + (((-q11EdgeS003G022082P02AtanDown) * q11EdgeS003G022082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P02AtanUp - q11EdgeS003G022082P02AtanDown)) = q11EdgeS003G022082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0adc49a95bd063bc : q11EdgeS003G022082P02AtanShifted.lo = N3.frac (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_629321ba88b0dcd0 : q11EdgeS003G022082P02AtanShifted.hi = N3.frac (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanShifted_exact : atanS q11EdgeS003G022082P02AtanReduced = q11EdgeS003G022082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P02AtanReduced q11EdgeS003G022082P02AtanRatio q11EdgeS003G022082P02AtanIndex q11EdgeS003G022082P02AtanSeries q11EdgeS003G022082P02AtanShifted
    q11EdgeS003G022082P02AtanIndex_exact q11EdgeS003G022082P02AtanRatio_exact q11EdgeS003G022082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P02AtanSeries.lo = N3.frac (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_734b61e560193448
  have hBridge9 : q11EdgeS003G022082P02AtanSeries.hi = N3.frac (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a832d9ed61134798
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-18670788763474895165758979504087223937118062569212459160127964038679932635195354167016261623830452515088601483994713560113216941574682004333268311925583 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P02AtanSeries.lo) = N3.frac (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-18670788763242007572177192894903465742761356219466595664677947819877523896534289818903709558875310910169639267707996036123191063320636852779740328959153 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P02AtanSeries.hi) = N3.frac (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P02AtanShifted.lo = N3.frac (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0adc49a95bd063bc
  have hBridge21 : q11EdgeS003G022082P02AtanShifted.hi = N3.frac (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_629321ba88b0dcd0
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P02AtanSeries.lo) = q11EdgeS003G022082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P02AtanSeries.hi) = q11EdgeS003G022082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_199d6120ea41633c : q11EdgeS003G022082P02AtanPositive.lo = N3.frac (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c551d329e9d802a1 : q11EdgeS003G022082P02AtanPositive.hi = N3.frac (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P02AtanPositive_exact : atanP q11EdgeS003G022082P02AtanMagnitude = q11EdgeS003G022082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P02AtanMagnitude q11EdgeS003G022082P02AtanReduced q11EdgeS003G022082P02AtanShifted q11EdgeS003G022082P02AtanPositive
    q11EdgeS003G022082P02AtanReduced_exact q11EdgeS003G022082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P02AtanMagnitude = N3.frac (9464927678510428663229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (9464927678510428663229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7820295925060428663228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P02AtanShifted.lo = N3.frac (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0adc49a95bd063bc
  have hBridge24 : q11EdgeS003G022082P02AtanShifted.hi = N3.frac (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_629321ba88b0dcd0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4200090987234910890542482360786479085396139055769593243619959038167973218848073595807526586541529559814650778401919170186911997417440075895955278077550992493862423583 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P02AtanShifted.hi) = N3.frac (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4200090987212700998832795570420304946972843386140943992125417832874667646253317909175957869390931011448230635354150961581202277884151945716567864146843071727294510049 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P02AtanShifted.lo) = N3.frac (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P02AtanPositive.lo = N3.frac (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_199d6120ea41633c
  have hBridge46 : q11EdgeS003G022082P02AtanPositive.hi = N3.frac (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c551d329e9d802a1
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P02AtanShifted.hi) = q11EdgeS003G022082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P02AtanShifted.lo) = q11EdgeS003G022082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P02AtanValue_exact : atanI q11EdgeS003G022082P02AtanArgument = q11EdgeS003G022082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P02AtanArgument q11EdgeS003G022082P02AtanMagnitude q11EdgeS003G022082P02AtanPositive q11EdgeS003G022082P02AtanValue
    q11EdgeS003G022082P02AtanMagnitude_exact q11EdgeS003G022082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P02AtanArgument = N3.frac (9464927678510428663229) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (9464927678510428663229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9464927678510428663229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P02AtanPositive.lo = N3.frac (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_199d6120ea41633c
  have hBridge10 : q11EdgeS003G022082P02AtanPositive.hi = N3.frac (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c551d329e9d802a1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1537945693033 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4449432742914334432332565498501570529089409568386841644073567901827135421969923444334812580757888670764476613761649017067861778414932766312309770857516167019733450752 rfl
  have hInt13 : (34147837037528118476144405890030380148197524871699273789914260370318673119099344121385384766337755178829771689806441989260634165882789525512261032759014078425805124577 : Int) * 1099511627776 < ((1537945693033 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19963616466978698564643831587615300346335174344172815559129683008993154504269024881762268740855825884946357433523726213544196218889501402372037621142483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P02AtanPositive.lo) = N3.frac (1537945693033) 1099511627776 := root129_rdn_cert (1537945693033 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1537945693035 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4456417853679869316718567406392857717633409346822637715347572341451256556694515641928674943996213020070738645660917778692584181314221338055311978086837324190995972095 rfl
  have hInt17 : (34147837037550328367976157926446019451605702526758507395785924495174776977710116062571054933119548468826677239462278770644898055652504531844708736676244170035794775071 : Int) * 1099511627776 ≤ (1537945693035 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19956631356213163680257829679724013157791174565737019487855678569369033369544432684168406377617501535640095401624457451919473815990212830629035413913162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G022082P02AtanPositive.hi) = N3.frac (1537945693035) 1099511627776 := root129_rup_cert (1537945693035 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P02AtanValue.lo = N3.frac (1537945693033) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082P02AtanValue.hi = N3.frac (1537945693035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537945693033 : Int) * 1099511627776 = (1537945693033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P02AtanPositive.lo) = q11EdgeS003G022082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537945693035 : Int) * 1099511627776 = (1537945693035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P02AtanPositive.hi) = q11EdgeS003G022082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P02 : EV := ⟨⟨((-253574828635 : Rat) / 1099511627776), ((-253574828631 : Rat) / 1099511627776)⟩, ⟨((1391117168339 : Rat) / 2199023255552), ((1391117168341 : Rat) / 2199023255552)⟩, ⟨((1537945693033 : Rat) / 1099511627776), ((1537945693035 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082P02AtU_exact : edge q11EdgeS003G022082P02U q11EdgeS003G022082Y = q11EdgeS003G022082P02 := by
  refine q11Edge082_exact q11EdgeS003G022082P02U q11EdgeS003G022082Y q11EdgeS003G022082P02LogArgument q11EdgeS003G022082P02AtanArgument q11EdgeS003G022082P02LogValue q11EdgeS003G022082P02AtanValue q11EdgeS003G022082P02
    q11EdgeS003G022082P02LogArgument_exact q11EdgeS003G022082P02AtanArgument_exact q11EdgeS003G022082P02LogValue_exact q11EdgeS003G022082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P02U = N3.frac (9464927678510428663229) (5103156446461967605000) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (5103156446461967605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103156446461967604999 rfl
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (9464927678510428663229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9464927678510428663229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P02LogValue.lo = N3.frac (1391117168339) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082P02LogValue.hi = N3.frac (1391117168341) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1391117168339 : Int) * (2199023255552 : Int) = (1391117168339 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) = N3.frac (1391117168339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1391117168341 : Int) * (2199023255552 : Int) = (1391117168341 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) = N3.frac (1391117168341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P02AtanValue.lo = N3.frac (1537945693033) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082P02AtanValue.hi = N3.frac (1537945693035) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1391117168339 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-807906087213 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) - (1 : Rat)) = N3.frac (-807906087213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9464927678510428663229 : Int) * (-807906087213 : Int) * (11221959702489971594898660392960000 : Int) = (-7646772686499384005524703480190777 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7646772686499384005524703480190777) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1537945693033 : Int) * (8767156017570290308514578432 : Int) = (3952116127880840997990390625 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.lo) = N3.frac (3952116127880840997990390625) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7646772686499384005524703480190777 : Int) * 8767156017570290308514578432 + (3952116127880840997990390625 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (-2588064042811907528097003480190777 : Int) * 11221959702489971594898660392960000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.lo)) = N3.frac (-2588064042811907528097003480190777) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1391117168341 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-807906087211 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) - (1 : Rat)) = N3.frac (-807906087211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9464927678510428663229 : Int) * (-807906087211 : Int) * (11221959702489971594898660392960000 : Int) = (-7646772686480454150167682622864319 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7646772686480454150167682622864319) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1537945693035 : Int) * (8767156017570290308514578432 : Int) = (3952116127885980472219921875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.hi) = N3.frac (3952116127885980472219921875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7646772686480454150167682622864319 : Int) * 8767156017570290308514578432 + (3952116127885980472219921875 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (-2588064042786399145726182622864319 : Int) * 11221959702489971594898660392960000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.hi)) = N3.frac (-2588064042786399145726182622864319) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-253574828635 : Int) * 11221959702489971594898660392960000 ≤ (-2588064042811907528097003480190777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7114331568920697203395570117378048 rfl
  have hInt80 : (-2588064042811907528097003480190777 : Int) * 1099511627776 < ((-253574828635 : Int)+1) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4107628133569274391503090275581951 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.lo))) = N3.frac (-253574828635) 1099511627776 := root129_rdn_cert (-253574828635 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-253574828631 : Int)-1) * 11221959702489971594898660392960000 < (-2588064042786399145726182622864319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1495215483924645303005279950995455 rfl
  have hInt84 : (-2588064042786399145726182622864319 : Int) * 1099511627776 ≤ (-253574828631 : Int) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9726744218565326291893380441964544 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.hi))) = N3.frac (-253574828631) 1099511627776 := root129_rup_cert (-253574828631 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P02.g.lo = N3.frac (-253574828635) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-253574828635 : Int) * 1099511627776 = (-253574828635 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.lo))) = q11EdgeS003G022082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P02.g.hi = N3.frac (-253574828631) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-253574828631 : Int) * 1099511627776 = (-253574828631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P02AtanValue.hi))) = q11EdgeS003G022082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P02.l.lo = N3.frac (1391117168339) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1391117168339 : Int) * 2199023255552 = (1391117168339 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.lo) = q11EdgeS003G022082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P02.l.hi = N3.frac (1391117168341) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1391117168341 : Int) * 2199023255552 = (1391117168341 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P02LogValue.hi) = q11EdgeS003G022082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P02.a.lo = N3.frac (1537945693033) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1537945693033 : Int) * 1099511627776 = (1537945693033 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082P02AtanValue.lo = q11EdgeS003G022082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P02.a.hi = N3.frac (1537945693035) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1537945693035 : Int) * 1099511627776 = (1537945693035 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082P02AtanValue.hi = q11EdgeS003G022082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P02_exact : edge (q11EdgeS003G022082X - pinnedEdge 2) q11EdgeS003G022082Y = q11EdgeS003G022082P02 := by
  rw [q11EdgeS003G022082P02U_exact]
  exact q11EdgeS003G022082P02AtU_exact

end Li2Lean.P0.Q11Data
end
