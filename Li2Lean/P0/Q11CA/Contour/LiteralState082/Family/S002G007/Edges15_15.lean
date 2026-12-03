/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082E2U : Rat := ((495857999792535461849 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082E2LogArgument : Rat := ((282891400544783714276709418590207734498801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082E2AtanArgument : Rat := ((495857999792535461849 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082E2U_exact : q11EdgeS002G007082X - 2 = q11EdgeS002G007082E2U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 1 - (2 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (495857999792535461849 : Int) * 1255646916662387005000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082X - (2 : Rat)) = N3.frac (495857999792535461849) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082E2U = N3.frac (495857999792535461849) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (495857999792535461849 : Int) * 1255646916662387005000 = (495857999792535461849 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X - (2 : Rat)) = q11EdgeS002G007082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082E2LogArgument_exact : q11EdgeS002G007082E2U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082E2LogArgument := by
  have hBridge1 : q11EdgeS002G007082E2U = N3.frac (495857999792535461849) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (495857999792535461849 : Int) * (495857999792535461849 : Int) * (1576649179323759456492209704392870025000000 : Int) = (245875155958254098126084418590207734498801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082E2U * q11EdgeS002G007082E2U) = N3.frac (245875155958254098126084418590207734498801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2U ^ 2) = (q11EdgeS002G007082E2U * q11EdgeS002G007082E2U) := pow_two q11EdgeS002G007082E2U
  have hBridge8 : (q11EdgeS002G007082E2U ^ 2) = N3.frac (245875155958254098126084418590207734498801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((245875155958254098126084418590207734498801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (282891400544783714276709418590207734498801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082E2U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (282891400544783714276709418590207734498801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082E2LogArgument = N3.frac (282891400544783714276709418590207734498801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282891400544783714276709418590207734498801 : Int) * 1576649179323759456492209704392870025000000 = (282891400544783714276709418590207734498801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082E2U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082E2AtanArgument_exact : q11EdgeS002G007082E2U / q11EdgeS002G007082Y = q11EdgeS002G007082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G007082E2U = N3.frac (495857999792535461849) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (495857999792535461849 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (495857999792535461849 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082E2U / q11EdgeS002G007082Y) = N3.frac (495857999792535461849) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082E2AtanArgument = N3.frac (495857999792535461849) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (495857999792535461849 : Int) * 192396061775000000000 = (495857999792535461849 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082E2U / q11EdgeS002G007082Y) = q11EdgeS002G007082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082E2LogK : Int := -2
def q11EdgeS002G007082E2LogDown : Rat := ((789122623791 : Rat) / 1099511627776)
def q11EdgeS002G007082E2LogUp : Rat := ((49320163987 : Rat) / 68719476736)
def q11EdgeS002G007082E2LogY : Rat := ((-310389003985 : Rat) / 1888634251567)
theorem q11EdgeS002G007082E2LogK_exact : logRed q11EdgeS002G007082E2LogArgument = q11EdgeS002G007082E2LogK := by
  have hBridge1 : q11EdgeS002G007082E2LogArgument = N3.frac (282891400544783714276709418590207734498801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-688967181262679009626036841158478780058799 : Int) * 282891400544783714276709418590207734498801 + (123618426592773748687349346876427828404543 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082E2LogArgument.num = (282891400544783714276709418590207734498801 : Int) ∧ q11EdgeS002G007082E2LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (-688967181262679009626036841158478780058799) (123618426592773748687349346876427828404543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 282891400544783714276709418590207734498801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (282891400544783714276709418590207734498801 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 282891400544783714276709418590207734498801 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197081147415469932061526213049108753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282891400544783714276709418590207734498801 : Int) * 8 * (197081147415469932061526213049108753125000 : Int) = (282891400544783714276709418590207734498801 : Int) * 1576649179323759456492209704392870025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G007082E2LogArgument / pow2z (-3 : Int)) = N3.frac (282891400544783714276709418590207734498801) (197081147415469932061526213049108753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (197081147415469932061526213049108753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197081147415469932061526213049108753124999 rfl
  have hInt42 : (4 : Int) * 197081147415469932061526213049108753125000 < (282891400544783714276709418590207734498801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60349611972471414584023403574188190996402 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G007082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 282891400544783714276709418590207734498801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G007082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G007082E2LogDown_exact : rdn (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK) = q11EdgeS002G007082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G007082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G007082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G007082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G007082E2LogArgument = N3.frac (282891400544783714276709418590207734498801) (1576649179323759456492209704392870025000000) := rfl
  have hInt11 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (282891400544783714276709418590207734498801 : Int) * 4 * (394162294830939864123052426098217506250000 : Int) = (282891400544783714276709418590207734498801 : Int) * 1576649179323759456492209704392870025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK) = N3.frac (282891400544783714276709418590207734498801) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (394162294830939864123052426098217506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (789122623791 : Int) * 394162294830939864123052426098217506250000 ≤ (282891400544783714276709418590207734498801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354572526919905548596338052552977836546576 rfl
  have hInt19 : (282891400544783714276709418590207734498801 : Int) * 1099511627776 < ((789122623791 : Int)+1) * 394162294830939864123052426098217506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39589767911034315526714373545239669703423 rfl
  have hBridge20 : (rdn (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK)) = N3.frac (789122623791) 1099511627776 := root129_rdn_cert (789122623791 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G007082E2LogDown = N3.frac (789122623791) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (789122623791 : Int) * 1099511627776 = (789122623791 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK)) = q11EdgeS002G007082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G007082E2LogUp_exact : rup (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK) = q11EdgeS002G007082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G007082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G007082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G007082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G007082E2LogArgument = N3.frac (282891400544783714276709418590207734498801) (1576649179323759456492209704392870025000000) := rfl
  have hInt18 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (282891400544783714276709418590207734498801 : Int) * 4 * (394162294830939864123052426098217506250000 : Int) = (282891400544783714276709418590207734498801 : Int) * 1576649179323759456492209704392870025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK) = N3.frac (282891400544783714276709418590207734498801) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (394162294830939864123052426098217506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((789122623792 : Int)-1) * 394162294830939864123052426098217506250000 < (282891400544783714276709418590207734498801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354572526919905548596338052552977836546575 rfl
  have hInt26 : (282891400544783714276709418590207734498801 : Int) * 1099511627776 ≤ (789122623792 : Int) * 394162294830939864123052426098217506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39589767911034315526714373545239669703424 rfl
  have hBridge27 : (rup (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK)) = N3.frac (789122623792) 1099511627776 := root129_rup_cert (789122623792 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G007082E2LogUp = N3.frac (49320163987) (68719476736) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (789122623792 : Int) * 68719476736 = (49320163987 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G007082E2LogArgument / pow2z q11EdgeS002G007082E2LogK)) = q11EdgeS002G007082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G007082E2LogY_exact : logCoordinate q11EdgeS002G007082E2LogDown = q11EdgeS002G007082E2LogY := by
  have hBridge1 : q11EdgeS002G007082E2LogDown = N3.frac (789122623791) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789122623791 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310389003985 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082E2LogDown - (1 : Rat)) = N3.frac (-310389003985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789122623791 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888634251567 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082E2LogDown + (1 : Rat)) = N3.frac (1888634251567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310389003985 : Int) * 1099511627776 * (1888634251567 : Int) = (-310389003985 : Int) * 1099511627776 * (1888634251567 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082E2LogDown - (1 : Rat)) / (q11EdgeS002G007082E2LogDown + (1 : Rat))) = N3.frac (-310389003985) (1888634251567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082E2LogDown = ((q11EdgeS002G007082E2LogDown - (1 : Rat)) / (q11EdgeS002G007082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082E2LogDown = N3.frac (-310389003985) (1888634251567) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt23 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310389003985 : Int) * 1888634251567 = (-310389003985 : Int) * 1888634251567 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082E2LogDown = q11EdgeS002G007082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082E2LogH0 : Rat := ((57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876 : Rat) / 57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451)
def q11EdgeS002G007082E2LogH1 : Rat := ((5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673 : Rat) / 16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459)
def q11EdgeS002G007082E2LogH2 : Rat := ((4581394207900614799627214908277177679835752200783422950895522587417964605856 : Rat) / 22464273019567873816348599217869221288604325475576010293367297513671514608655)
def q11EdgeS002G007082E2LogH3 : Rat := ((183803982152920166489655708486789723348547866479897 : Rat) / 1259582566579338568054574470539463959373931065682979)
def q11EdgeS002G007082E2LogH4 : Rat := ((40103404702265667774432404 : Rat) / 353126994283012181953593411)
def q11EdgeS002G007082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082E2LogP1 : Rat := ((96341333794800345880225 : Rat) / 3566939336192042241955489)
def q11EdgeS002G007082E2LogP2 : Rat := ((9281652597361139213631459491175293130046050625 : Rat) / 12723056228074126950046206773125898579534657229121)
def q11EdgeS002G007082E2LogP3 : Rat := ((894206791049745128962548772214850947572777734454486423032250536390625 : Rat) / 45382369736500755184542624682564083411321869647628303622964237401356595169)
def q11EdgeS002G007082E2LogP4 : Rat := ((86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625 : Rat) / 161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641)
def q11EdgeS002G007082E2LogP5 : Rat := ((8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625 : Rat) / 577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449)
def q11EdgeS002G007082E2LogP6 : Rat := ((799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625 : Rat) / 2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561)
theorem q11EdgeS002G007082E2LogH6_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 6 0 = q11EdgeS002G007082E2LogH6 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082E2LogH5_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 5 1 = q11EdgeS002G007082E2LogH5 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96341333794800345880225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3566939336192042241955489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH6)) = q11EdgeS002G007082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 5 0 q11EdgeS002G007082E2LogH6 q11EdgeS002G007082E2LogH5 q11EdgeS002G007082E2LogH6_exact hBridge32
theorem q11EdgeS002G007082E2LogH4_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 4 2 = q11EdgeS002G007082E2LogH4 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH4 = N3.frac (40103404702265667774432404) (353126994283012181953593411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39236332698112464661510379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96341333794800345880225 : Int) * (1 : Int) * (39236332698112464661510379 : Int) = (96341333794800345880225 : Int) * 3566939336192042241955489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH5) = N3.frac (96341333794800345880225) (39236332698112464661510379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39236332698112464661510379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353126994283012181953593411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39236332698112464661510379 + (96341333794800345880225 : Int) * 9) * (353126994283012181953593411 : Int) = (40103404702265667774432404 : Int) * 9 * 39236332698112464661510379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH5)) = N3.frac (40103404702265667774432404) (353126994283012181953593411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353126994283012181953593411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353126994283012181953593411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40103404702265667774432404 : Int) * 353126994283012181953593411 = (40103404702265667774432404 : Int) * 353126994283012181953593411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH5)) = q11EdgeS002G007082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 4 1 q11EdgeS002G007082E2LogH5 q11EdgeS002G007082E2LogH4 q11EdgeS002G007082E2LogH5_exact hBridge32
theorem q11EdgeS002G007082E2LogH3_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 3 3 = q11EdgeS002G007082E2LogH3 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH3 = N3.frac (183803982152920166489655708486789723348547866479897) (1259582566579338568054574470539463959373931065682979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E2LogH4 = N3.frac (40103404702265667774432404) (353126994283012181953593411) := rfl
  have hInt19 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353126994283012181953593411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1259582566579338568054574470539463959373931065682979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96341333794800345880225 : Int) * (40103404702265667774432404 : Int) * (1259582566579338568054574470539463959373931065682979 : Int) = (3863615498728942481859355552580586295129142810900 : Int) * 3566939336192042241955489 * 353126994283012181953593411 := rfl
  have hBridge23 : ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH4) = N3.frac (3863615498728942481859355552580586295129142810900) (1259582566579338568054574470539463959373931065682979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1259582566579338568054574470539463959373931065682979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1259582566579338568054574470539463959373931065682979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1259582566579338568054574470539463959373931065682979 + (3863615498728942481859355552580586295129142810900 : Int) * 7) * (1259582566579338568054574470539463959373931065682979 : Int) = (183803982152920166489655708486789723348547866479897 : Int) * 7 * 1259582566579338568054574470539463959373931065682979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH4)) = N3.frac (183803982152920166489655708486789723348547866479897) (1259582566579338568054574470539463959373931065682979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1259582566579338568054574470539463959373931065682979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1259582566579338568054574470539463959373931065682979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183803982152920166489655708486789723348547866479897 : Int) * 1259582566579338568054574470539463959373931065682979 = (183803982152920166489655708486789723348547866479897 : Int) * 1259582566579338568054574470539463959373931065682979 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH4)) = q11EdgeS002G007082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 3 2 q11EdgeS002G007082E2LogH4 q11EdgeS002G007082E2LogH3 q11EdgeS002G007082E2LogH4_exact hBridge32
theorem q11EdgeS002G007082E2LogH2_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 2 4 = q11EdgeS002G007082E2LogH2 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH2 = N3.frac (4581394207900614799627214908277177679835752200783422950895522587417964605856) (22464273019567873816348599217869221288604325475576010293367297513671514608655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E2LogH3 = N3.frac (183803982152920166489655708486789723348547866479897) (1259582566579338568054574470539463959373931065682979) := rfl
  have hInt19 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1259582566579338568054574470539463959373931065682979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4492854603913574763269719843573844257720865095115202058673459502734302921731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96341333794800345880225 : Int) * (183803982152920166489655708486789723348547866479897 : Int) * (4492854603913574763269719843573844257720865095115202058673459502734302921731 : Int) = (17707920797408007271499012940666684422977421133644178444412616936732336825 : Int) * 3566939336192042241955489 * 1259582566579338568054574470539463959373931065682979 := rfl
  have hBridge23 : ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH3) = N3.frac (17707920797408007271499012940666684422977421133644178444412616936732336825) (4492854603913574763269719843573844257720865095115202058673459502734302921731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4492854603913574763269719843573844257720865095115202058673459502734302921731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22464273019567873816348599217869221288604325475576010293367297513671514608655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4492854603913574763269719843573844257720865095115202058673459502734302921731 + (17707920797408007271499012940666684422977421133644178444412616936732336825 : Int) * 5) * (22464273019567873816348599217869221288604325475576010293367297513671514608655 : Int) = (4581394207900614799627214908277177679835752200783422950895522587417964605856 : Int) * 5 * 4492854603913574763269719843573844257720865095115202058673459502734302921731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH3)) = N3.frac (4581394207900614799627214908277177679835752200783422950895522587417964605856) (22464273019567873816348599217869221288604325475576010293367297513671514608655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22464273019567873816348599217869221288604325475576010293367297513671514608655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22464273019567873816348599217869221288604325475576010293367297513671514608655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4581394207900614799627214908277177679835752200783422950895522587417964605856 : Int) * 22464273019567873816348599217869221288604325475576010293367297513671514608655 = (4581394207900614799627214908277177679835752200783422950895522587417964605856 : Int) * 22464273019567873816348599217869221288604325475576010293367297513671514608655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH3)) = q11EdgeS002G007082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 2 3 q11EdgeS002G007082E2LogH3 q11EdgeS002G007082E2LogH2 q11EdgeS002G007082E2LogH3_exact hBridge32
theorem q11EdgeS002G007082E2LogH1_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 1 5 = q11EdgeS002G007082E2LogH1 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH1 = N3.frac (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673) (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E2LogH2 = N3.frac (4581394207900614799627214908277177679835752200783422950895522587417964605856) (22464273019567873816348599217869221288604325475576010293367297513671514608655) := rfl
  have hInt19 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22464273019567873816348599217869221288604325475576010293367297513671514608655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96341333794800345880225 : Int) * (4581394207900614799627214908277177679835752200783422950895522587417964605856 : Int) * (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) = (88275525725783612473736374489206194728586601255838545428533400478144723332417788698023143101919520 : Int) * 3566939336192042241955489 * 22464273019567873816348599217869221288604325475576010293367297513671514608655 := rfl
  have hBridge23 : ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH2) = N3.frac (88275525725783612473736374489206194728586601255838545428533400478144723332417788698023143101919520) (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 + (88275525725783612473736374489206194728586601255838545428533400478144723332417788698023143101919520 : Int) * 3) * (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) = (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673 : Int) * 3 * 16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH2)) = N3.frac (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673) (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673 : Int) * 16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 = (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673 : Int) * 16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH2)) = q11EdgeS002G007082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 1 4 q11EdgeS002G007082E2LogH2 q11EdgeS002G007082E2LogH1 q11EdgeS002G007082E2LogH2_exact hBridge32
theorem q11EdgeS002G007082E2LogH0_exact : hsum (q11EdgeS002G007082E2LogY ^ 2) 0 6 = q11EdgeS002G007082E2LogH0 := by
  have hBridge1 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt2 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge6 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge8 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E2LogH0 = N3.frac (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876) (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E2LogH1 = N3.frac (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673) (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459) := rfl
  have hInt19 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96341333794800345880225 : Int) * (5430188798556066025273488077236356536990649021112512224082065368774137589342324261393411544286196673 : Int) * (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) = (523151631610475811398144244859717805074141800157669607173591913146740927139518884976844611230321770087652680007569651491425 : Int) * 3566939336192042241955489 * 16025739818490847238399255108241451026786187259570021035960595904887978598029719418086165203552831459 := rfl
  have hBridge23 : ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH1) = N3.frac (523151631610475811398144244859717805074141800157669607173591913146740927139518884976844611230321770087652680007569651491425) (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 + (523151631610475811398144244859717805074141800157669607173591913146740927139518884976844611230321770087652680007569651491425 : Int) * 1) * (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) = (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876 : Int) * 1 * 57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH1)) = N3.frac (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876) (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876 : Int) * 57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 = (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876 : Int) * 57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082E2LogY ^ 2) * q11EdgeS002G007082E2LogH1)) = q11EdgeS002G007082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 0 5 q11EdgeS002G007082E2LogH1 q11EdgeS002G007082E2LogH0 q11EdgeS002G007082E2LogH1_exact hBridge32
theorem q11EdgeS002G007082E2LogP0_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082E2LogP0 := by
  have hBridge1 : q11EdgeS002G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082E2LogP1_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082E2LogP1 := by
  have hBridge1 : q11EdgeS002G007082E2LogP1 = N3.frac (96341333794800345880225) (3566939336192042241955489) := rfl
  have hBridge2 : q11EdgeS002G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt4 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge8 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge10 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96341333794800345880225 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1 * 3566939336192042241955489 := rfl
  have hBridge15 : (q11EdgeS002G007082E2LogP0 * (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96341333794800345880225 : Int) * 3566939336192042241955489 = (96341333794800345880225 : Int) * 3566939336192042241955489 := rfl
  have hBridge19 : (q11EdgeS002G007082E2LogP0 * (q11EdgeS002G007082E2LogY ^ 2)) = q11EdgeS002G007082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 0 q11EdgeS002G007082E2LogP0 q11EdgeS002G007082E2LogP1 q11EdgeS002G007082E2LogP0_exact hBridge19
theorem q11EdgeS002G007082E2LogP2_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082E2LogP2 := by
  have hBridge1 : q11EdgeS002G007082E2LogP2 = N3.frac (9281652597361139213631459491175293130046050625) (12723056228074126950046206773125898579534657229121) := rfl
  have hBridge2 : q11EdgeS002G007082E2LogP1 = N3.frac (96341333794800345880225) (3566939336192042241955489) := rfl
  have hBridge3 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt4 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge8 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge10 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge9.trans hBridge8
  have hInt11 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12723056228074126950046206773125898579534657229121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96341333794800345880225 : Int) * (96341333794800345880225 : Int) * (12723056228074126950046206773125898579534657229121 : Int) = (9281652597361139213631459491175293130046050625 : Int) * 3566939336192042241955489 * 3566939336192042241955489 := rfl
  have hBridge15 : (q11EdgeS002G007082E2LogP1 * (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (9281652597361139213631459491175293130046050625) (12723056228074126950046206773125898579534657229121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12723056228074126950046206773125898579534657229121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12723056228074126950046206773125898579534657229121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9281652597361139213631459491175293130046050625 : Int) * 12723056228074126950046206773125898579534657229121 = (9281652597361139213631459491175293130046050625 : Int) * 12723056228074126950046206773125898579534657229121 := rfl
  have hBridge19 : (q11EdgeS002G007082E2LogP1 * (q11EdgeS002G007082E2LogY ^ 2)) = q11EdgeS002G007082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 1 q11EdgeS002G007082E2LogP1 q11EdgeS002G007082E2LogP2 q11EdgeS002G007082E2LogP1_exact hBridge19
theorem q11EdgeS002G007082E2LogP3_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082E2LogP3 := by
  have hBridge1 : q11EdgeS002G007082E2LogP3 = N3.frac (894206791049745128962548772214850947572777734454486423032250536390625) (45382369736500755184542624682564083411321869647628303622964237401356595169) := rfl
  have hBridge2 : q11EdgeS002G007082E2LogP2 = N3.frac (9281652597361139213631459491175293130046050625) (12723056228074126950046206773125898579534657229121) := rfl
  have hBridge3 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt4 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge8 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge10 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge9.trans hBridge8
  have hInt11 : (12723056228074126950046206773125898579534657229121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45382369736500755184542624682564083411321869647628303622964237401356595169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9281652597361139213631459491175293130046050625 : Int) * (96341333794800345880225 : Int) * (45382369736500755184542624682564083411321869647628303622964237401356595169 : Int) = (894206791049745128962548772214850947572777734454486423032250536390625 : Int) * 12723056228074126950046206773125898579534657229121 * 3566939336192042241955489 := rfl
  have hBridge15 : (q11EdgeS002G007082E2LogP2 * (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (894206791049745128962548772214850947572777734454486423032250536390625) (45382369736500755184542624682564083411321869647628303622964237401356595169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45382369736500755184542624682564083411321869647628303622964237401356595169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45382369736500755184542624682564083411321869647628303622964237401356595169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (894206791049745128962548772214850947572777734454486423032250536390625 : Int) * 45382369736500755184542624682564083411321869647628303622964237401356595169 = (894206791049745128962548772214850947572777734454486423032250536390625 : Int) * 45382369736500755184542624682564083411321869647628303622964237401356595169 := rfl
  have hBridge19 : (q11EdgeS002G007082E2LogP2 * (q11EdgeS002G007082E2LogY ^ 2)) = q11EdgeS002G007082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 2 q11EdgeS002G007082E2LogP2 q11EdgeS002G007082E2LogP3 q11EdgeS002G007082E2LogP2_exact hBridge19
theorem q11EdgeS002G007082E2LogP4_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082E2LogP4 := by
  have hBridge1 : q11EdgeS002G007082E2LogP4 = N3.frac (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625) (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641) := rfl
  have hBridge2 : q11EdgeS002G007082E2LogP3 = N3.frac (894206791049745128962548772214850947572777734454486423032250536390625) (45382369736500755184542624682564083411321869647628303622964237401356595169) := rfl
  have hBridge3 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt4 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge8 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge10 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge9.trans hBridge8
  have hInt11 : (45382369736500755184542624682564083411321869647628303622964237401356595169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (894206791049745128962548772214850947572777734454486423032250536390625 : Int) * (96341333794800345880225 : Int) * (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 : Int) = (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625 : Int) * 45382369736500755184542624682564083411321869647628303622964237401356595169 * 3566939336192042241955489 := rfl
  have hBridge15 : (q11EdgeS002G007082E2LogP3 * (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625) (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625 : Int) * 161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 = (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625 : Int) * 161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 := rfl
  have hBridge19 : (q11EdgeS002G007082E2LogP3 * (q11EdgeS002G007082E2LogY ^ 2)) = q11EdgeS002G007082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 3 q11EdgeS002G007082E2LogP3 q11EdgeS002G007082E2LogP4 q11EdgeS002G007082E2LogP3_exact hBridge19
theorem q11EdgeS002G007082E2LogP5_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082E2LogP5 := by
  have hBridge1 : q11EdgeS002G007082E2LogP5 = N3.frac (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625) (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449) := rfl
  have hBridge2 : q11EdgeS002G007082E2LogP4 = N3.frac (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625) (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641) := rfl
  have hBridge3 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt4 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge8 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge10 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge9.trans hBridge8
  have hInt11 : (161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86149074938100781849292369105957265062223961727303081105321395799886805366391533160062890625 : Int) * (96341333794800345880225 : Int) * (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 : Int) = (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625 : Int) * 161876159782735830690901566749913646735214012722929505413743392978666450485148680990769345490432641 * 3566939336192042241955489 := rfl
  have hBridge15 : (q11EdgeS002G007082E2LogP4 * (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625) (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625 : Int) * 577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 = (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625 : Int) * 577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 := rfl
  have hBridge19 : (q11EdgeS002G007082E2LogP4 * (q11EdgeS002G007082E2LogY ^ 2)) = q11EdgeS002G007082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 4 q11EdgeS002G007082E2LogP4 q11EdgeS002G007082E2LogP5 q11EdgeS002G007082E2LogP4_exact hBridge19
theorem q11EdgeS002G007082E2LogP6_exact : (q11EdgeS002G007082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082E2LogP6 := by
  have hBridge1 : q11EdgeS002G007082E2LogP6 = N3.frac (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625) (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561) := rfl
  have hBridge2 : q11EdgeS002G007082E2LogP5 = N3.frac (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625) (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449) := rfl
  have hBridge3 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hInt4 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge8 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge10 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge9.trans hBridge8
  have hInt11 : (577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8299716784724836369766956492373014831704535840352646216217148158269477361672823188665366460974616091263623525390625 : Int) * (96341333794800345880225 : Int) * (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 : Int) = (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625 : Int) * 577402441920748708831834407815820452463126188747642795038603059533007674643812145190967149356064072314541515590496474716449 * 3566939336192042241955489 := rfl
  have hBridge15 : (q11EdgeS002G007082E2LogP5 * (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625) (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625 : Int) * 2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 = (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625 : Int) * 2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 := rfl
  have hBridge19 : (q11EdgeS002G007082E2LogP5 * (q11EdgeS002G007082E2LogY ^ 2)) = q11EdgeS002G007082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2LogY ^ 2) 5 q11EdgeS002G007082E2LogP5 q11EdgeS002G007082E2LogP6 q11EdgeS002G007082E2LogP5_exact hBridge19
def q11EdgeS002G007082E2LogPositive : QI := ⟨((-472238600691 : Rat) / 274877906944), ((-1888954402473 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082E2LogPositive_exact : logPos q11EdgeS002G007082E2LogArgument q11EdgeS002G007082E2LogK = q11EdgeS002G007082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082E2LogArgument q11EdgeS002G007082E2LogK q11EdgeS002G007082E2LogDown q11EdgeS002G007082E2LogUp q11EdgeS002G007082E2LogY q11EdgeS002G007082E2LogH0 q11EdgeS002G007082E2LogP6 q11EdgeS002G007082E2LogPositive
    q11EdgeS002G007082E2LogDown_exact q11EdgeS002G007082E2LogUp_exact q11EdgeS002G007082E2LogY_exact q11EdgeS002G007082E2LogH0_exact q11EdgeS002G007082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E2LogDown = N3.frac (789122623791) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082E2LogUp = N3.frac (49320163987) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G007082E2LogY = N3.frac (-310389003985) (1888634251567) := rfl
  have hBridge7 : q11EdgeS002G007082E2LogH0 = N3.frac (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876) (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451) := rfl
  have hBridge8 : q11EdgeS002G007082E2LogP6 = N3.frac (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625) (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789122623791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789122623790 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888634251567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888634251566 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310389003985 : Int) * 1 < (0 : Int) * 1888634251567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310389003984 rfl
  have hBridge16 : q11EdgeS002G007082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082E2LogY) = N3.frac (310389003985) (1888634251567) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310389003985) (1888634251567))
  have hInt18 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310389003985 : Int) * (57685993381764597985749750618625942598923634486174306315995294806914500716876921258882592397480664929227262723466720648419876 : Int) * (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) = (-17905098029651215430530802317977443912561689241239840190520074229064634768564996069377840188308756810678370592444753908357278675717205860 : Int) * 1888634251567 * 57162841750154122174351606373766224793849492686016636708821702893767759789737402373905747786250343159139610043459150996928451 := rfl
  have hBridge22 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0) = N3.frac (-17905098029651215430530802317977443912561689241239840190520074229064634768564996069377840188308756810678370592444753908357278675717205860) (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17905098029651215430530802317977443912561689241239840190520074229064634768564996069377840188308756810678370592444753908357278675717205860 : Int) * (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) = (-35810196059302430861061604635954887825123378482479680381040148458129269537129992138755680376617513621356741184889507816714557351434411720 : Int) * 1 * 107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) = N3.frac (-35810196059302430861061604635954887825123378482479680381040148458129269537129992138755680376617513621356741184889507816714557351434411720) (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3889754582545427095503516499031016590455402299910260916171376558511953474910239929410708554688586333476297881674891886317564466445210546201314659185102649375087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310389003985 : Int) * (799605785159482545277438371421964265431366980433768130762039465412918389015317343509332253937481137372613243536553071066233027402587890625 : Int) * (3889754582545427095503516499031016590455402299910260916171376558511953474910239929410708554688586333476297881674891886317564466445210546201314659185102649375087 : Int) = (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * 1888634251567 * 2059559482900459623560515366546852049874921593609910854356605176325248344727718335735134488105164136791178958722746057368715723835058591652554138561 := rfl
  have hBridge32 : ((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) = N3.frac (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625) (3889754582545427095503516499031016590455402299910260916171376558511953474910239929410708554688586333476297881674891886317564466445210546201314659185102649375087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888634251567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310389003985 : Int) * (-310389003985 : Int) * (3566939336192042241955489 : Int) = (96341333794800345880225 : Int) * 1888634251567 * 1888634251567 := rfl
  have hBridge37 : (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) = N3.frac (96341333794800345880225) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082E2LogY ^ 2) = (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogY) := pow_two q11EdgeS002G007082E2LogY
  have hBridge39 : (q11EdgeS002G007082E2LogY ^ 2) = N3.frac (96341333794800345880225) (3566939336192042241955489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3566939336192042241955489 - (96341333794800345880225 : Int) * 1) * (3566939336192042241955489 : Int) = (3470598002397241896075264 : Int) * 1 * 3566939336192042241955489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2)) = N3.frac (3470598002397241896075264) (3566939336192042241955489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3889754582545427095503516499031016590455402299910260916171376558511953474910239929410708554688586333476297881674891886317564466445210546201314659185102649375087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3566939336192042241955489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3784694162589721062031927408962014589057619537137752030713208795894027896141900568565993490552837316184368848605586450696882615313634830051860268473498743078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3470598002397241896075264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * 3566939336192042241955489 * (3784694162589721062031927408962014589057619537137752030713208795894027896141900568565993490552837316184368848605586450696882615313634830051860268473498743078912 : Int) = (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * 3889754582545427095503516499031016590455402299910260916171376558511953474910239929410708554688586333476297881674891886317564466445210546201314659185102649375087 * (3470598002397241896075264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))) = N3.frac (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625) (3784694162589721062031927408962014589057619537137752030713208795894027896141900568565993490552837316184368848605586450696882615313634830051860268473498743078912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3784694162589721062031927408962014589057619537137752030713208795894027896141900568565993490552837316184368848605586450696882615313634830051860268473498743078912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * (1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 : Int) = (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * 1 * 3784694162589721062031927408962014589057619537137752030713208795894027896141900568565993490552837316184368848605586450696882615313634830051860268473498743078912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2)))) = N3.frac (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625) (1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G007082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G007082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G007082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G007082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49320163987 : Int) * 1099511627776 - (789122623791 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G007082E2LogUp - q11EdgeS002G007082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789122623791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789122623791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789122623791 : Int) = (1 : Int) * 1099511627776 * (789122623791 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082E2LogUp - q11EdgeS002G007082E2LogDown) / q11EdgeS002G007082E2LogDown) = N3.frac (1) (789122623791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35810196059302430861061604635954887825123378482479680381040148458129269537129992138755680376617513621356741184889507816714557351434411720 : Int) * 1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 - (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * 107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717) * (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) = (-20713799159668331867059055712573562066517400022187571845919266836918028268172022136882047616856122776518521066585402175324640132115372100746070729722320462256305 : Int) * 107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 * 1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) = N3.frac (-20713799159668331867059055712573562066517400022187571845919266836918028268172022136882047616856122776518521066585402175324640132115372100746070729722320462256305) (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20713799159668331867059055712573562066517400022187571845919266836918028268172022136882047616856122776518521066585402175324640132115372100746070729722320462256305 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048) * (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 : Int) = (-51157165558973802997573671849444518141468638489635463809252103614391157404564006521225331489869142339458150078348311375424789417778673925794382025035666185508083705100541292389 : Int) * 62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogK : Rat) * L2.hi)) = N3.frac (-51157165558973802997573671849444518141468638489635463809252103614391157404564006521225331489869142339458150078348311375424789417778673925794382025035666185508083705100541292389) (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35810196059302430861061604635954887825123378482479680381040148458129269537129992138755680376617513621356741184889507816714557351434411720 : Int) * 1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 + (248188843236295681606656761597883976499504163433854273367664668716777595518555115160557742852089864688810384477930946668340991341400466982515869140625 : Int) * 107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717) * (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) = (-20713799143287868213463540726534215801057057573220297059284884794652160132864700832657410016259311748280589997123916799781197652004866672213639908876273098975055 : Int) * 107959700846245190939656424787222160826555015483897671197076014951217511119204936219908211060884383945658555790092709986821206970233632717 * 1892347081294860531015963704481007294528809768568876015356604397947013948070950284282996745276418658092184424302793225348441307656817415025930134236749371539456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) = N3.frac (-20713799143287868213463540726534215801057057573220297059284884794652160132864700832657410016259311748280589997123916799781197652004866672213639908876273098975055) (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789122623791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20713799143287868213463540726534215801057057573220297059284884794652160132864700832657410016259311748280589997123916799781197652004866672213639908876273098975055 : Int) * 789122623791 + (1 : Int) * 62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048) * (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) = (-20713799143208732915855764023475766759318407471556466681497473319468885013070953846734935083593921389986682559234430132977820221783826087691160856417812832610127 : Int) * 62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 * 789122623791 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogUp - q11EdgeS002G007082E2LogDown) / q11EdgeS002G007082E2LogDown)) = N3.frac (-20713799143208732915855764023475766759318407471556466681497473319468885013070953846734935083593921389986682559234430132977820221783826087691160856417812832610127) (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20713799143208732915855764023475766759318407471556466681497473319468885013070953846734935083593921389986682559234430132977820221783826087691160856417812832610127 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048) * (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 : Int) = (-51157165551125254608459202990504748347840877528519220615692125624157407503691487895769658532527526612369929342541266548068019816750455481958214212874288479439143833856289345691 : Int) * 62447453682730397523526802247873240719450722362772908506767945132251460286341359381338892594121815717042086001992176436498563152674974695855694429812729260802048 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogUp - q11EdgeS002G007082E2LogDown) / q11EdgeS002G007082E2LogDown)) + ((q11EdgeS002G007082E2LogK : Rat) * L2.lo)) = N3.frac (-51157165551125254608459202990504748347840877528519220615692125624157407503691487895769658532527526612369929342541266548068019816750455481958214212874288479439143833856289345691) (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1888954402764 : Int) * 29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 ≤ (-51157165558973802997573671849444518141468638489635463809252103614391157404564006521225331489869142339458150078348311375424789417778673925794382025035666185508083705100541292389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22531822856893136766158615994054698200081209857498603197116795276440290057997830733198122025888817283755528438983801260985977688999825081479756052023602934442689866667850203136 rfl
  have hInt115 : (-51157165558973802997573671849444518141468638489635463809252103614391157404564006521225331489869142339458150078348311375424789417778673925794382025035666185508083705100541292389 : Int) * 1099511627776 < ((-1888954402764 : Int)+1) * 29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7245443494201298698474754523615571155430799936151503474582702486359669261279627162719242377893939386739545834121904208383225474469000590601091893100417289557310133332149796863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogK : Rat) * L2.hi))) = N3.frac (-1888954402764) 1099511627776 := root129_rdn_cert (-1888954402764 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1888954402473 : Int)-1) * 29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 < (-51157165551125254608459202990504748347840877528519220615692125624157407503691487895769658532527526612369929342541266548068019816750455481958214212874288479439143833856289345691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16694796033459146309008781204051631680745165403979708732905828305273684007180083977346162725540740822984296413571854663447604774650885189486862364674689880878002264042618486783 rfl
  have hInt119 : (-51157165551125254608459202990504748347840877528519220615692125624157407503691487895769658532527526612369929342541266548068019816750455481958214212874288479439143833856289345691 : Int) * 1099511627776 ≤ (-1888954402473 : Int) * 29777266351094435464633370517670269355512009793650106671699497762799959319277457895917364403782756670495074273105705469369203163468825672080847945124020224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13082470317635289155624589313618637674766844389670397938793669457526275312097373918571201678242015847510777859533850805921598388817940482593985580449330343121997735957381513216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogUp - q11EdgeS002G007082E2LogDown) / q11EdgeS002G007082E2LogDown)) + ((q11EdgeS002G007082E2LogK : Rat) * L2.lo))) = N3.frac (-1888954402473) 1099511627776 := root129_rup_cert (-1888954402473 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082E2LogPositive.lo = N3.frac (-472238600691) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G007082E2LogPositive.hi = N3.frac (-1888954402473) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1888954402764 : Int) * 274877906944 = (-472238600691 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogK : Rat) * L2.hi))) = q11EdgeS002G007082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1888954402473 : Int) * 1099511627776 = (-1888954402473 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082E2LogY * q11EdgeS002G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E2LogY) * q11EdgeS002G007082E2LogP6) / ((1 : Rat) - (q11EdgeS002G007082E2LogY ^ 2))))) + ((q11EdgeS002G007082E2LogUp - q11EdgeS002G007082E2LogDown) / q11EdgeS002G007082E2LogDown)) + ((q11EdgeS002G007082E2LogK : Rat) * L2.lo))) = q11EdgeS002G007082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082E2LogValue : QI := ⟨((-472238600691 : Rat) / 274877906944), ((-1888954402473 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082E2LogValue_exact : logI q11EdgeS002G007082E2LogArgument = q11EdgeS002G007082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082E2LogArgument q11EdgeS002G007082E2LogK q11EdgeS002G007082E2LogPositive q11EdgeS002G007082E2LogValue q11EdgeS002G007082E2LogK_exact q11EdgeS002G007082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E2LogArgument = N3.frac (282891400544783714276709418590207734498801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (282891400544783714276709418590207734498801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282891400544783714276709418590207734498800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082E2LogPositive.lo = N3.frac (-472238600691) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G007082E2LogPositive.hi = N3.frac (-1888954402473) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082E2LogValue.lo = N3.frac (-472238600691) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G007082E2LogValue.hi = N3.frac (-1888954402473) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-472238600691 : Int) * 274877906944 = (-472238600691 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G007082E2LogPositive.lo = q11EdgeS002G007082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1888954402473 : Int) * 1099511627776 = (-1888954402473 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082E2LogPositive.hi = q11EdgeS002G007082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082E2AtanMagnitude : Rat := ((495857999792535461849 : Rat) / 192396061775000000000)
def q11EdgeS002G007082E2AtanReduced : Rat := ((192396061775000000000 : Rat) / 495857999792535461849)
def q11EdgeS002G007082E2AtanRatio : Rat := ((-111065876242535461849 : Rat) / 1184112061360070923698)
def q11EdgeS002G007082E2AtanDown : Rat := ((-51565314789 : Rat) / 549755813888)
def q11EdgeS002G007082E2AtanUp : Rat := ((-103130629577 : Rat) / 1099511627776)
def q11EdgeS002G007082E2AtanIndex : Nat := 2
theorem q11EdgeS002G007082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082E2AtanArgument = q11EdgeS002G007082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082E2AtanArgument = N3.frac (495857999792535461849) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (495857999792535461849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495857999792535461849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082E2AtanMagnitude = N3.frac (495857999792535461849) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (495857999792535461849 : Int) * 192396061775000000000 = (495857999792535461849 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082E2AtanArgument = q11EdgeS002G007082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082E2AtanMagnitude = q11EdgeS002G007082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G007082E2AtanMagnitude = N3.frac (495857999792535461849) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (495857999792535461849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303461938017535461848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (495857999792535461849 : Int) = (192396061775000000000 : Int) * 1 * (495857999792535461849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082E2AtanMagnitude) = N3.frac (192396061775000000000) (495857999792535461849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082E2AtanReduced = N3.frac (192396061775000000000) (495857999792535461849) := rfl
  have hInt14 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 495857999792535461849 = (192396061775000000000 : Int) * 495857999792535461849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082E2AtanMagnitude) = q11EdgeS002G007082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082E2AtanIndex_exact : atIdx q11EdgeS002G007082E2AtanReduced = q11EdgeS002G007082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G007082E2AtanReduced = N3.frac (192396061775000000000) (495857999792535461849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (495857999792535461849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495857999792535461848 rfl
  have hInt12 : (1 : Int) * 495857999792535461849 ≤ (192396061775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043310494407464538151 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G007082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (495857999792535461849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495857999792535461848 rfl
  have hInt24 : (3 : Int) * 495857999792535461849 ≤ (192396061775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51594494822393614453 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G007082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (495857999792535461849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495857999792535461848 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (192396061775000000000 : Int) * 8 < (5 : Int) * 495857999792535461849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940121504762677309244 rfl
  have hBridge37 : q11EdgeS002G007082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G007082E2AtanIndex]
theorem q11EdgeS002G007082E2AtanRatio_exact : (q11EdgeS002G007082E2AtanReduced - (q11EdgeS002G007082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082E2AtanReduced * ((q11EdgeS002G007082E2AtanIndex : Rat) / 4)) = q11EdgeS002G007082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G007082E2AtanReduced = N3.frac (192396061775000000000) (495857999792535461849) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G007082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G007082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G007082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (991715999585070923698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 2 - (1 : Int) * 495857999792535461849) * (991715999585070923698 : Int) = (-111065876242535461849 : Int) * 495857999792535461849 * 2 := rfl
  have hBridge16 : (q11EdgeS002G007082E2AtanReduced - ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-111065876242535461849) (991715999585070923698) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (1 : Int) * (495857999792535461849 : Int) = (96198030887500000000 : Int) * 495857999792535461849 * 2 := rfl
  have hBridge22 : (q11EdgeS002G007082E2AtanReduced * ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (96198030887500000000) (495857999792535461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 495857999792535461849 + (96198030887500000000 : Int) * 1) * (495857999792535461849 : Int) = (592056030680035461849 : Int) * 1 * 495857999792535461849 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082E2AtanReduced * ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (592056030680035461849) (495857999792535461849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (991715999585070923698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (495857999792535461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1184112061360070923698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592056030680035461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-111065876242535461849 : Int) * 495857999792535461849 * (1184112061360070923698 : Int) = (-111065876242535461849 : Int) * 991715999585070923698 * (592056030680035461849 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082E2AtanReduced - ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082E2AtanReduced * ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-111065876242535461849) (1184112061360070923698) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082E2AtanRatio = N3.frac (-111065876242535461849) (1184112061360070923698) := rfl
  have hInt35 : (1184112061360070923698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1184112061360070923698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-111065876242535461849 : Int) * 1184112061360070923698 = (-111065876242535461849 : Int) * 1184112061360070923698 := rfl
  have hBridge38 : ((q11EdgeS002G007082E2AtanReduced - ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082E2AtanReduced * ((q11EdgeS002G007082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082E2AtanDown_exact : rdn q11EdgeS002G007082E2AtanRatio = q11EdgeS002G007082E2AtanDown := by
  have hBridge1 : q11EdgeS002G007082E2AtanRatio = N3.frac (-111065876242535461849) (1184112061360070923698) := rfl
  have hInt2 : 0 < (1184112061360070923698 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103130629578 : Int) * 1184112061360070923698 ≤ (-111065876242535461849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1169549084708803221620 rfl
  have hInt4 : (-111065876242535461849 : Int) * 1099511627776 < ((-103130629578 : Int)+1) * 1184112061360070923698 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14562976651267702077 rfl
  have hBridge5 : (rdn q11EdgeS002G007082E2AtanRatio) = N3.frac (-103130629578) 1099511627776 := root129_rdn_cert (-103130629578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103130629578 : Int) * 549755813888 = (-51565314789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082E2AtanRatio) = q11EdgeS002G007082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082E2AtanUp_exact : rup q11EdgeS002G007082E2AtanRatio = q11EdgeS002G007082E2AtanUp := by
  have hBridge1 : q11EdgeS002G007082E2AtanRatio = N3.frac (-111065876242535461849) (1184112061360070923698) := rfl
  have hInt2 : 0 < (1184112061360070923698 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103130629577 : Int)-1) * 1184112061360070923698 < (-111065876242535461849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1169549084708803221619 rfl
  have hInt4 : (-111065876242535461849 : Int) * 1099511627776 ≤ (-103130629577 : Int) * 1184112061360070923698 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14562976651267702078 rfl
  have hBridge5 : (rup q11EdgeS002G007082E2AtanRatio) = N3.frac (-103130629577) 1099511627776 := root129_rup_cert (-103130629577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082E2AtanUp = N3.frac (-103130629577) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103130629577 : Int) * 1099511627776 = (-103130629577 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082E2AtanRatio) = q11EdgeS002G007082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082E2AtanH0 : Rat := ((968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G007082E2AtanH1 : Rat := ((3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G007082E2AtanH2 : Rat := ((2112470136055763972359150070949108258398564427936959201732914213339723013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G007082E2AtanH3 : Rat := ((997956383767283112799560321877470495331111356311 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G007082E2AtanH4 : Rat := ((3300615168736632271411295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G007082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082E2AtanP1 : Rat := ((2658981689288662114521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G007082E2AtanP2 : Rat := ((7070183623972387274722045828297734919059441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G007082E2AtanP3 : Rat := ((18799488796051133360050148478500093471286441781266286023548242761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G007082E2AtanP4 : Rat := ((49987496476687319299852357596613598211342943858269289052309888198151627883644091232481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G007082E2AtanP5 : Rat := ((132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G007082E2AtanP6 : Rat := ((353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G007082E2AtanH6_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 6 0 = q11EdgeS002G007082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082E2AtanH5_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 5 1 = q11EdgeS002G007082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2658981689288662114521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH6)) = q11EdgeS002G007082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E2AtanDown ^ 2) 5 0 q11EdgeS002G007082E2AtanH6 q11EdgeS002G007082E2AtanH5 q11EdgeS002G007082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bd6de7ce12f760f7 : q11EdgeS002G007082E2AtanH4 = N3.frac (3300615168736632271411295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanH4_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 4 2 = q11EdgeS002G007082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH4 = N3.frac (3300615168736632271411295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd6de7ce12f760f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2658981689288662114521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2658981689288662114521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH5) = N3.frac (-2658981689288662114521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2658981689288662114521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300615168736632271411295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH5)) = N3.frac (3300615168736632271411295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300615168736632271411295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300615168736632271411295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH5)) = q11EdgeS002G007082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E2AtanDown ^ 2) 4 1 q11EdgeS002G007082E2AtanH5 q11EdgeS002G007082E2AtanH4 q11EdgeS002G007082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8689d6f016d364f8 : q11EdgeS002G007082E2AtanH3 = N3.frac (997956383767283112799560321877470495331111356311) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanH3_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 3 3 = q11EdgeS002G007082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH3 = N3.frac (997956383767283112799560321877470495331111356311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8689d6f016d364f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E2AtanH4 = N3.frac (3300615168736632271411295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd6de7ce12f760f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2658981689288662114521 : Int) * (3300615168736632271411295 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-975141699673234780781857230710582954620323855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH4) = N3.frac (-975141699673234780781857230710582954620323855) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-975141699673234780781857230710582954620323855 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997956383767283112799560321877470495331111356311 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH4)) = N3.frac (997956383767283112799560321877470495331111356311) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997956383767283112799560321877470495331111356311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997956383767283112799560321877470495331111356311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH4)) = q11EdgeS002G007082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E2AtanDown ^ 2) 3 2 q11EdgeS002G007082E2AtanH4 q11EdgeS002G007082E2AtanH3 q11EdgeS002G007082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_623054981a8e2497 : q11EdgeS002G007082E2AtanH2 = N3.frac (2112470136055763972359150070949108258398564427936959201732914213339723013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanH2_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 2 4 = q11EdgeS002G007082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH2 = N3.frac (2112470136055763972359150070949108258398564427936959201732914213339723013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_623054981a8e2497
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E2AtanH3 = N3.frac (997956383767283112799560321877470495331111356311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8689d6f016d364f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2658981689288662114521 : Int) * (997956383767283112799560321877470495331111356311 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2653547751145934834150946926443116191275427098303971451428649518092031 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH3) = N3.frac (-2653547751145934834150946926443116191275427098303971451428649518092031) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2653547751145934834150946926443116191275427098303971451428649518092031 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112470136055763972359150070949108258398564427936959201732914213339723013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH3)) = N3.frac (2112470136055763972359150070949108258398564427936959201732914213339723013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112470136055763972359150070949108258398564427936959201732914213339723013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112470136055763972359150070949108258398564427936959201732914213339723013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH3)) = q11EdgeS002G007082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E2AtanDown ^ 2) 2 3 q11EdgeS002G007082E2AtanH3 q11EdgeS002G007082E2AtanH2 q11EdgeS002G007082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49605a788b96f805 : q11EdgeS002G007082E2AtanH1 = N3.frac (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanH1_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 1 5 = q11EdgeS002G007082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH1 = N3.frac (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49605a788b96f805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E2AtanH2 = N3.frac (2112470136055763972359150070949108258398564427936959201732914213339723013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_623054981a8e2497
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2658981689288662114521 : Int) * (2112470136055763972359150070949108258398564427936959201732914213339723013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5617019410941405181745203561288012566283000041019807828707011330737294252205048707257025171773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH2) = N3.frac (-5617019410941405181745203561288012566283000041019807828707011330737294252205048707257025171773) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5617019410941405181745203561288012566283000041019807828707011330737294252205048707257025171773 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH2)) = N3.frac (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH2)) = q11EdgeS002G007082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E2AtanDown ^ 2) 1 4 q11EdgeS002G007082E2AtanH2 q11EdgeS002G007082E2AtanH1 q11EdgeS002G007082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ded18368aece927e : q11EdgeS002G007082E2AtanH0 = N3.frac (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanH0_exact : hsum (-q11EdgeS002G007082E2AtanDown ^ 2) 0 6 = q11EdgeS002G007082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge8 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (-2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E2AtanH0 = N3.frac (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ded18368aece927e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E2AtanH1 = N3.frac (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49605a788b96f805
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2658981689288662114521 : Int) * (3195473195007606963056652502110188947152874597952375406317047009021673251718176306061199250541641 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2832234904712655059947536693127680903861571598564198201179814449061040770337491116882967729816084465168699848540422987 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH1) = N3.frac (-2832234904712655059947536693127680903861571598564198201179814449061040770337491116882967729816084465168699848540422987) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2832234904712655059947536693127680903861571598564198201179814449061040770337491116882967729816084465168699848540422987 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH1)) = N3.frac (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082E2AtanDown ^ 2)) * q11EdgeS002G007082E2AtanH1)) = q11EdgeS002G007082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E2AtanDown ^ 2) 0 5 q11EdgeS002G007082E2AtanH1 q11EdgeS002G007082E2AtanH0 q11EdgeS002G007082E2AtanH1_exact hBridge33
theorem q11EdgeS002G007082E2AtanP0_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65327267552f1675 : q11EdgeS002G007082E2AtanP1 = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanP1_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP1 = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65327267552f1675
  have hBridge2 : q11EdgeS002G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge10 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2658981689288662114521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E2AtanP0 * (q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2658981689288662114521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2658981689288662114521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E2AtanP0 * (q11EdgeS002G007082E2AtanDown ^ 2)) = q11EdgeS002G007082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2AtanDown ^ 2) 0 q11EdgeS002G007082E2AtanP0 q11EdgeS002G007082E2AtanP1 q11EdgeS002G007082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0e01e9fb3c3445f0 : q11EdgeS002G007082E2AtanP2 = N3.frac (7070183623972387274722045828297734919059441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanP2_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP2 = N3.frac (7070183623972387274722045828297734919059441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e01e9fb3c3445f0
  have hBridge2 : q11EdgeS002G007082E2AtanP1 = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65327267552f1675
  have hBridge3 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge10 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2658981689288662114521 : Int) * (2658981689288662114521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7070183623972387274722045828297734919059441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E2AtanP1 * (q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (7070183623972387274722045828297734919059441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7070183623972387274722045828297734919059441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7070183623972387274722045828297734919059441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E2AtanP1 * (q11EdgeS002G007082E2AtanDown ^ 2)) = q11EdgeS002G007082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2AtanDown ^ 2) 1 q11EdgeS002G007082E2AtanP1 q11EdgeS002G007082E2AtanP2 q11EdgeS002G007082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_644930b4c804d12a : q11EdgeS002G007082E2AtanP3 = N3.frac (18799488796051133360050148478500093471286441781266286023548242761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanP3_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP3 = N3.frac (18799488796051133360050148478500093471286441781266286023548242761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_644930b4c804d12a
  have hBridge2 : q11EdgeS002G007082E2AtanP2 = N3.frac (7070183623972387274722045828297734919059441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0e01e9fb3c3445f0
  have hBridge3 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge10 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7070183623972387274722045828297734919059441 : Int) * (2658981689288662114521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18799488796051133360050148478500093471286441781266286023548242761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E2AtanP2 * (q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (18799488796051133360050148478500093471286441781266286023548242761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18799488796051133360050148478500093471286441781266286023548242761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18799488796051133360050148478500093471286441781266286023548242761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E2AtanP2 * (q11EdgeS002G007082E2AtanDown ^ 2)) = q11EdgeS002G007082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2AtanDown ^ 2) 2 q11EdgeS002G007082E2AtanP2 q11EdgeS002G007082E2AtanP3 q11EdgeS002G007082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fbdd76e939666246 : q11EdgeS002G007082E2AtanP4 = N3.frac (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanP4_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP4 = N3.frac (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fbdd76e939666246
  have hBridge2 : q11EdgeS002G007082E2AtanP3 = N3.frac (18799488796051133360050148478500093471286441781266286023548242761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_644930b4c804d12a
  have hBridge3 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge10 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18799488796051133360050148478500093471286441781266286023548242761 : Int) * (2658981689288662114521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E2AtanP3 * (q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E2AtanP3 * (q11EdgeS002G007082E2AtanDown ^ 2)) = q11EdgeS002G007082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2AtanDown ^ 2) 3 q11EdgeS002G007082E2AtanP3 q11EdgeS002G007082E2AtanP4 q11EdgeS002G007082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac6e9f38e260bd29 : q11EdgeS002G007082E2AtanP5 = N3.frac (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanP5_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP5 = N3.frac (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac6e9f38e260bd29
  have hBridge2 : q11EdgeS002G007082E2AtanP4 = N3.frac (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fbdd76e939666246
  have hBridge3 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge10 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49987496476687319299852357596613598211342943858269289052309888198151627883644091232481 : Int) * (2658981689288662114521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E2AtanP4 * (q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E2AtanP4 * (q11EdgeS002G007082E2AtanDown ^ 2)) = q11EdgeS002G007082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2AtanDown ^ 2) 4 q11EdgeS002G007082E2AtanP4 q11EdgeS002G007082E2AtanP5 q11EdgeS002G007082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a300452c22ca7541 : q11EdgeS002G007082E2AtanP6 = N3.frac (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanP6_exact : (q11EdgeS002G007082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G007082E2AtanP6 = N3.frac (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a300452c22ca7541
  have hBridge2 : q11EdgeS002G007082E2AtanP5 = N3.frac (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac6e9f38e260bd29
  have hBridge3 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51565314789 : Int) * (-51565314789 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2658981689288662114521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E2AtanDown ^ 2) = (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanDown) := pow_two q11EdgeS002G007082E2AtanDown
  have hBridge10 : (q11EdgeS002G007082E2AtanDown ^ 2) = N3.frac (2658981689288662114521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132915837824893093829375318223318080839309558627161608442361158981797510694787012728883468566564402456956601 : Int) * (2658981689288662114521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E2AtanP5 * (q11EdgeS002G007082E2AtanDown ^ 2)) = N3.frac (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E2AtanP5 * (q11EdgeS002G007082E2AtanDown ^ 2)) = q11EdgeS002G007082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E2AtanDown ^ 2) 5 q11EdgeS002G007082E2AtanP5 q11EdgeS002G007082E2AtanP6 q11EdgeS002G007082E2AtanP5_exact hBridge19
def q11EdgeS002G007082E2AtanSeries : QI := ⟨((-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989 : Rat) / (5005 * 2 ^ 507)), ((-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G007082E2AtanShifted : QI := ⟨((74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371 : Rat) / (477313995361328125 * 2 ^ 507)), ((14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G007082E2AtanPositive : QI := ⟨((48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567 : Rat) / (95462799072265625 * 2 ^ 507)), ((240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G007082E2AtanValue : QI := ⟨((660076331503 : Rat) / 549755813888), ((41254770719 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_45472b0bdb393bc0 : q11EdgeS002G007082E2AtanSeries.lo = N3.frac (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a70576d962862476 : q11EdgeS002G007082E2AtanSeries.hi = N3.frac (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanSeries_exact : atser q11EdgeS002G007082E2AtanRatio = q11EdgeS002G007082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082E2AtanRatio q11EdgeS002G007082E2AtanDown q11EdgeS002G007082E2AtanUp q11EdgeS002G007082E2AtanH0 q11EdgeS002G007082E2AtanP6 q11EdgeS002G007082E2AtanSeries
    q11EdgeS002G007082E2AtanDown_exact q11EdgeS002G007082E2AtanUp_exact q11EdgeS002G007082E2AtanH0_exact q11EdgeS002G007082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E2AtanDown = N3.frac (-51565314789) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082E2AtanUp = N3.frac (-103130629577) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082E2AtanH0 = N3.frac (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ded18368aece927e
  have hBridge7 : q11EdgeS002G007082E2AtanP6 = N3.frac (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a300452c22ca7541
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-51565314789 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51565314788 rfl
  have hBridge11 : q11EdgeS002G007082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-51565314789 : Int) * (968033197774447312730608011374410963253303204025704407697066135031553543679353778348364552790548236924306613832619523253 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-49916936569441669901448929261886793859609291259647739830364009804653638927534338860629950667973828220890823707833687473008050288617 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanH0) = N3.frac (-49916936569441669901448929261886793859609291259647739830364009804653638927534338860629950667973828220890823707833687473008050288617) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G007082E2AtanDown) = N3.frac (51565314789) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51565314789) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51565314789 : Int) * (353420778992852091674731815259907926317216129896141406503029821414780882544866255387722395279350268300099529980231029130988903121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) = N3.frac (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) / (13 : Rat)) = N3.frac (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-49916936569441669901448929261886793859609291259647739830364009804653638927534338860629950667973828220890823707833687473008050288617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanH0) - (((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) / (13 : Rat))) = N3.frac (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-49916936569441669901448929261886793859609291259647739830364009804653638927534338860629950667973828220890823707833687473008050288617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (18224253721740016488124632251030546071703467208242845502785944423507629545885263874971572558324784176286240183461555964084871904300189556469 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-196124088728300095391405244288703971519789840773136569492670476637728686190776312323475486756805797518584323421744949737526348161161983726708293434181054859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanH0) + (((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) / (13 : Rat))) = N3.frac (-196124088728300095391405244288703971519789840773136569492670476637728686190776312323475486756805797518584323421744949737526348161161983726708293434181054859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103130629577 : Int) * 549755813888 - (-51565314789 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G007082E2AtanUp - q11EdgeS002G007082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-196124088728300095391405244288703971519789840773136569492670476637728686190776312323475486756805797518584323421744949737526348161161983726708293434181054859 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanH0) + (((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G007082E2AtanUp - q11EdgeS002G007082E2AtanDown)) = N3.frac (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G007082E2AtanSeries.lo = N3.frac (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45472b0bdb393bc0
  have hBridge53 : q11EdgeS002G007082E2AtanSeries.hi = N3.frac (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a70576d962862476
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanH0) - (((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) / (13 : Rat))) = q11EdgeS002G007082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G007082E2AtanDown * q11EdgeS002G007082E2AtanH0) + (((-q11EdgeS002G007082E2AtanDown) * q11EdgeS002G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G007082E2AtanUp - q11EdgeS002G007082E2AtanDown)) = q11EdgeS002G007082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cf2e195602deb2dd : q11EdgeS002G007082E2AtanShifted.lo = N3.frac (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fda20f75c18bae06 : q11EdgeS002G007082E2AtanShifted.hi = N3.frac (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanShifted_exact : atanS q11EdgeS002G007082E2AtanReduced = q11EdgeS002G007082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082E2AtanReduced q11EdgeS002G007082E2AtanRatio q11EdgeS002G007082E2AtanIndex q11EdgeS002G007082E2AtanSeries q11EdgeS002G007082E2AtanShifted
    q11EdgeS002G007082E2AtanIndex_exact q11EdgeS002G007082E2AtanRatio_exact q11EdgeS002G007082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G007082E2AtanSeries.lo = N3.frac (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45472b0bdb393bc0
  have hBridge9 : q11EdgeS002G007082E2AtanSeries.hi = N3.frac (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a70576d962862476
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-196124088728314128066770984101399827486623134293611781162420823628765831367982413198225818409989525629454233505560690142467613559254329078074604580139535989 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G007082E2AtanSeries.lo) = N3.frac (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-196124088726392825921882351085815190497436960235994023874501753418728432213368477172988068918829463040333251972080040827582178221270416695668884514752590219 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G007082E2AtanSeries.hi) = N3.frac (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G007082E2AtanShifted.lo = N3.frac (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf2e195602deb2dd
  have hBridge21 : q11EdgeS002G007082E2AtanShifted.hi = N3.frac (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fda20f75c18bae06
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G007082E2AtanSeries.lo) = q11EdgeS002G007082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G007082E2AtanSeries.hi) = q11EdgeS002G007082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G007082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa923f2d8ba9c815 : q11EdgeS002G007082E2AtanPositive.lo = N3.frac (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58848a01690acba9 : q11EdgeS002G007082E2AtanPositive.hi = N3.frac (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E2AtanPositive_exact : atanP q11EdgeS002G007082E2AtanMagnitude = q11EdgeS002G007082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082E2AtanMagnitude q11EdgeS002G007082E2AtanReduced q11EdgeS002G007082E2AtanShifted q11EdgeS002G007082E2AtanPositive
    q11EdgeS002G007082E2AtanReduced_exact q11EdgeS002G007082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E2AtanMagnitude = N3.frac (495857999792535461849) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (495857999792535461849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303461938017535461848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082E2AtanShifted.lo = N3.frac (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf2e195602deb2dd
  have hBridge24 : q11EdgeS002G007082E2AtanShifted.hi = N3.frac (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fda20f75c18bae06
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (14804364499150749298487796298971166513043526645758168746426949122873893963825857511291403446682148323998735752522619004001275029262598670384521030215953456094923910231777 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082E2AtanShifted.hi) = N3.frac (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (74021822495570516841275336897361018520571234312070130077731522598544729582718334816045749318973566508608199819224316662107416998949007101398364179646079899855028373417371 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082E2AtanShifted.lo) = N3.frac (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082E2AtanPositive.lo = N3.frac (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa923f2d8ba9c815
  have hBridge46 : q11EdgeS002G007082E2AtanPositive.hi = N3.frac (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58848a01690acba9
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082E2AtanShifted.hi) = q11EdgeS002G007082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082E2AtanShifted.lo) = q11EdgeS002G007082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082E2AtanValue_exact : atanI q11EdgeS002G007082E2AtanArgument = q11EdgeS002G007082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082E2AtanArgument q11EdgeS002G007082E2AtanMagnitude q11EdgeS002G007082E2AtanPositive q11EdgeS002G007082E2AtanValue
    q11EdgeS002G007082E2AtanMagnitude_exact q11EdgeS002G007082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E2AtanArgument = N3.frac (495857999792535461849) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (495857999792535461849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495857999792535461849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082E2AtanPositive.lo = N3.frac (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa923f2d8ba9c815
  have hBridge10 : q11EdgeS002G007082E2AtanPositive.hi = N3.frac (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58848a01690acba9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1320152663006 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12972200039287774468136837455701207384781376753313464988875532019872222849236020551762018981856917904262424483653564513932868295183665711662953138399394839329442986196992 rfl
  have hInt13 : (48024880776620998015892001411167175655276332333006823001315515955990627396267191676557462513875271791796286019389959919637584604688497508562700573458674756099859400673567 : Int) * 1099511627776 < ((1320152663006 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27026139786200970794109291530192673857514261529024277372852674272415740165913872385715439055474992023814206019418794263901927527599919230309481628653405160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS002G007082E2AtanPositive.lo) = N3.frac (1320152663006) 1099511627776 := root129_rdn_cert (1320152663006 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1320152663008 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66332434176228663220243316248126273953539564162028618796896367475108278478188394619250495637176255584035777333633585855623742459216985294412337836711201841973199995142143 rfl
  have hInt17 : (240124403883288219731623610148967910952584213806402175692038193752836320776790116280505779559192281393803845491271875704288796933383282762783613734296650784668199050285669 : Int) * 1099511627776 ≤ (1320152663008 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133659264951215063090987328681343132257938627249660093011744663986331536597561070068136794549483294056347375181728208033550236654700939415449835998552798158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS002G007082E2AtanPositive.hi) = N3.frac (1320152663008) 1099511627776 := root129_rup_cert (1320152663008 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082E2AtanValue.lo = N3.frac (660076331503) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G007082E2AtanValue.hi = N3.frac (41254770719) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1320152663006 : Int) * 549755813888 = (660076331503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082E2AtanPositive.lo) = q11EdgeS002G007082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1320152663008 : Int) * 34359738368 = (41254770719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082E2AtanPositive.hi) = q11EdgeS002G007082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082E2 : EV := ⟨⟨((-302448096293 : Rat) / 549755813888), ((-604896192527 : Rat) / 1099511627776)⟩, ⟨((-472238600691 : Rat) / 549755813888), ((-1888954402473 : Rat) / 2199023255552)⟩, ⟨((660076331503 : Rat) / 549755813888), ((41254770719 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G007082E2AtU_exact : edge q11EdgeS002G007082E2U q11EdgeS002G007082Y = q11EdgeS002G007082E2 := by
  refine q11Edge082_exact q11EdgeS002G007082E2U q11EdgeS002G007082Y q11EdgeS002G007082E2LogArgument q11EdgeS002G007082E2AtanArgument q11EdgeS002G007082E2LogValue q11EdgeS002G007082E2AtanValue q11EdgeS002G007082E2
    q11EdgeS002G007082E2LogArgument_exact q11EdgeS002G007082E2AtanArgument_exact q11EdgeS002G007082E2LogValue_exact q11EdgeS002G007082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E2U = N3.frac (495857999792535461849) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (495857999792535461849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495857999792535461849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082E2LogValue.lo = N3.frac (-472238600691) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G007082E2LogValue.hi = N3.frac (-1888954402473) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-472238600691 : Int) * (549755813888 : Int) = (-472238600691 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) = N3.frac (-472238600691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1888954402473 : Int) * (2199023255552 : Int) = (-1888954402473 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) = N3.frac (-1888954402473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082E2AtanValue.lo = N3.frac (660076331503) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G007082E2AtanValue.hi = N3.frac (41254770719) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-472238600691 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1021994414579 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1021994414579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (495857999792535461849 : Int) * (-1021994414579 : Int) * (690299192625688276450609725440000 : Int) = (-506764106212286182786466143896571 : Int) * 1255646916662387005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) - (1 : Rat))) = N3.frac (-506764106212286182786466143896571) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (660076331503 : Int) * (2157184976955275863908155392 : Int) = (396862770787708020618203125 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.lo) = N3.frac (396862770787708020618203125) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-506764106212286182786466143896571 : Int) * 2157184976955275863908155392 + (396862770787708020618203125 : Int) * 690299192625688276450609725440000) * (690299192625688276450609725440000 : Int) = (-379768019560219616188641143896571 : Int) * 690299192625688276450609725440000 * 2157184976955275863908155392 := rfl
  have hBridge57 : ((q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.lo)) = N3.frac (-379768019560219616188641143896571) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1888954402473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4087977658025 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4087977658025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110447870820110124232097556070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (495857999792535461849 : Int) * (-4087977658025 : Int) * (110447870820110124232097556070400 : Int) = (-81082256988194002128249470247529 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) - (1 : Rat))) = N3.frac (-81082256988194002128249470247529) (110447870820110124232097556070400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134824061059704741494259712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (41254770719 : Int) * (134824061059704741494259712 : Int) = (24803923174269328644453125 : Int) * 251129383332477401 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.hi) = N3.frac (24803923174269328644453125) (134824061059704741494259712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110447870820110124232097556070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134824061059704741494259712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110447870820110124232097556070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81082256988194002128249470247529 : Int) * 134824061059704741494259712 + (24803923174269328644453125 : Int) * 110447870820110124232097556070400) * (110447870820110124232097556070400 : Int) = (-60762883123832568102713470247529 : Int) * 110447870820110124232097556070400 * 134824061059704741494259712 := rfl
  have hBridge77 : ((q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.hi)) = N3.frac (-60762883123832568102713470247529) (110447870820110124232097556070400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690299192625688276450609725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-604896192586 : Int) * 690299192625688276450609725440000 ≤ (-379768019560219616188641143896571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543768831051643789633395993083904 rfl
  have hInt80 : (-379768019560219616188641143896571 : Int) * 1099511627776 < ((-604896192586 : Int)+1) * 690299192625688276450609725440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146530361574044486817213732356095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.lo))) = N3.frac (-604896192586) 1099511627776 := root129_rdn_cert (-604896192586 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110447870820110124232097556070400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-604896192527 : Int)-1) * 110447870820110124232097556070400 < (-60762883123832568102713470247529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61020227364017799656597090205695 rfl
  have hInt84 : (-60762883123832568102713470247529 : Int) * 1099511627776 ≤ (-604896192527 : Int) * 110447870820110124232097556070400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49427643456092324575500465864704 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.hi))) = N3.frac (-604896192527) 1099511627776 := root129_rup_cert (-604896192527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082E2.g.lo = N3.frac (-302448096293) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-604896192586 : Int) * 549755813888 = (-302448096293 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.lo))) = q11EdgeS002G007082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082E2.g.hi = N3.frac (-604896192527) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-604896192527 : Int) * 1099511627776 = (-604896192527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E2AtanValue.hi))) = q11EdgeS002G007082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082E2.l.lo = N3.frac (-472238600691) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-472238600691 : Int) * 549755813888 = (-472238600691 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.lo) = q11EdgeS002G007082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082E2.l.hi = N3.frac (-1888954402473) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1888954402473 : Int) * 2199023255552 = (-1888954402473 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E2LogValue.hi) = q11EdgeS002G007082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082E2.a.lo = N3.frac (660076331503) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (660076331503 : Int) * 549755813888 = (660076331503 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G007082E2AtanValue.lo = q11EdgeS002G007082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082E2.a.hi = N3.frac (41254770719) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (41254770719 : Int) * 34359738368 = (41254770719 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G007082E2AtanValue.hi = q11EdgeS002G007082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082E2_exact : edge (q11EdgeS002G007082X - 2) q11EdgeS002G007082Y = q11EdgeS002G007082E2 := by
  rw [q11EdgeS002G007082E2U_exact]
  exact q11EdgeS002G007082E2AtU_exact

end Li2Lean.P0.Q11Data
end
