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
def q11EdgeS002G007082P02U : Rat := ((2379328374786115969349 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082P02LogArgument : Rat := ((5698219759648869555021783334317517907483801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082P02AtanArgument : Rat := ((2379328374786115969349 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082P02U_exact : q11EdgeS002G007082X - pinnedEdge 2 = q11EdgeS002G007082P02U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (16 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (2379328374786115969349 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 2) = N3.frac (2379328374786115969349) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P02U = N3.frac (2379328374786115969349) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2379328374786115969349 : Int) * 1255646916662387005000 = (2379328374786115969349 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 2) = q11EdgeS002G007082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P02LogArgument_exact : q11EdgeS002G007082P02U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P02LogArgument := by
  have hBridge1 : q11EdgeS002G007082P02U = N3.frac (2379328374786115969349) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2379328374786115969349 : Int) * (2379328374786115969349 : Int) * (1576649179323759456492209704392870025000000 : Int) = (5661203515062339938871158334317517907483801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082P02U * q11EdgeS002G007082P02U) = N3.frac (5661203515062339938871158334317517907483801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02U ^ 2) = (q11EdgeS002G007082P02U * q11EdgeS002G007082P02U) := pow_two q11EdgeS002G007082P02U
  have hBridge8 : (q11EdgeS002G007082P02U ^ 2) = N3.frac (5661203515062339938871158334317517907483801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5661203515062339938871158334317517907483801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (5698219759648869555021783334317517907483801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P02U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (5698219759648869555021783334317517907483801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P02LogArgument = N3.frac (5698219759648869555021783334317517907483801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5698219759648869555021783334317517907483801 : Int) * 1576649179323759456492209704392870025000000 = (5698219759648869555021783334317517907483801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P02U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P02AtanArgument_exact : q11EdgeS002G007082P02U / q11EdgeS002G007082Y = q11EdgeS002G007082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P02U = N3.frac (2379328374786115969349) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2379328374786115969349 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (2379328374786115969349 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P02U / q11EdgeS002G007082Y) = N3.frac (2379328374786115969349) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P02AtanArgument = N3.frac (2379328374786115969349) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2379328374786115969349 : Int) * 192396061775000000000 = (2379328374786115969349 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P02U / q11EdgeS002G007082Y) = q11EdgeS002G007082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P02LogK : Int := 2
def q11EdgeS002G007082P02LogDown : Rat := ((248361325617 : Rat) / 274877906944)
def q11EdgeS002G007082P02LogUp : Rat := ((993445302469 : Rat) / 1099511627776)
def q11EdgeS002G007082P02LogY : Rat := ((-26516581327 : Rat) / 523239232561)
theorem q11EdgeS002G007082P02LogK_exact : logRed q11EdgeS002G007082P02LogArgument = q11EdgeS002G007082P02LogK := by
  have hBridge1 : q11EdgeS002G007082P02LogArgument = N3.frac (5698219759648869555021783334317517907483801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (160391758152825654551506620579197032956201 : Int) * 5698219759648869555021783334317517907483801 + (-579677139072406074999292871629836431327702 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P02LogArgument.num = (5698219759648869555021783334317517907483801 : Int) ∧ q11EdgeS002G007082P02LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (160391758152825654551506620579197032956201) (-579677139072406074999292871629836431327702) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5698219759648869555021783334317517907483801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5698219759648869555021783334317517907483801 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5698219759648869555021783334317517907483801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5698219759648869555021783334317517907483801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (5698219759648869555021783334317517907483801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P02LogArgument / pow2z (2 : Int)) = N3.frac (5698219759648869555021783334317517907483801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6306596717295037825968838817571480100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6306596717295037825968838817571480099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5698219759648869555021783334317517907483801 : Int) * 3 ≤ (4 : Int) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8131727590233542638810005267333366677548597 rfl
  have hBridge42 : (q11EdgeS002G007082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6306596717295037825968838817571480100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6306596717295037825968838817571480099999999 rfl
  have hInt45 : (2 : Int) * 6306596717295037825968838817571480100000000 ≤ (5698219759648869555021783334317517907483801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4481465844356533013127672367809593522451403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5698219759648869555021783334317517907483801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G007082P02LogDown_exact : rdn (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK) = q11EdgeS002G007082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogArgument = N3.frac (5698219759648869555021783334317517907483801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5698219759648869555021783334317517907483801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (5698219759648869555021783334317517907483801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK) = N3.frac (5698219759648869555021783334317517907483801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6306596717295037825968838817571480100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993445302468 : Int) * 6306596717295037825968838817571480100000000 ≤ (5698219759648869555021783334317517907483801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31306825175564788804395334600523061656576 rfl
  have hInt18 : (5698219759648869555021783334317517907483801 : Int) * 1099511627776 < ((993445302468 : Int)+1) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6275289892119473037164443482970957038343423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK)) = N3.frac (993445302468) 1099511627776 := root129_rdn_cert (993445302468 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P02LogDown = N3.frac (248361325617) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993445302468 : Int) * 274877906944 = (248361325617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK)) = q11EdgeS002G007082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P02LogUp_exact : rup (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK) = q11EdgeS002G007082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogArgument = N3.frac (5698219759648869555021783334317517907483801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5698219759648869555021783334317517907483801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (5698219759648869555021783334317517907483801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK) = N3.frac (5698219759648869555021783334317517907483801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6306596717295037825968838817571480100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993445302469 : Int)-1) * 6306596717295037825968838817571480100000000 < (5698219759648869555021783334317517907483801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31306825175564788804395334600523061656575 rfl
  have hInt18 : (5698219759648869555021783334317517907483801 : Int) * 1099511627776 ≤ (993445302469 : Int) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6275289892119473037164443482970957038343424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK)) = N3.frac (993445302469) 1099511627776 := root129_rup_cert (993445302469 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P02LogUp = N3.frac (993445302469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993445302469 : Int) * 1099511627776 = (993445302469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P02LogArgument / pow2z q11EdgeS002G007082P02LogK)) = q11EdgeS002G007082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P02LogY_exact : logCoordinate q11EdgeS002G007082P02LogDown = q11EdgeS002G007082P02LogY := by
  have hBridge1 : q11EdgeS002G007082P02LogDown = N3.frac (248361325617) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((248361325617 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-26516581327 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P02LogDown - (1 : Rat)) = N3.frac (-26516581327) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((248361325617 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (523239232561 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P02LogDown + (1 : Rat)) = N3.frac (523239232561) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26516581327 : Int) * 274877906944 * (523239232561 : Int) = (-26516581327 : Int) * 274877906944 * (523239232561 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P02LogDown - (1 : Rat)) / (q11EdgeS002G007082P02LogDown + (1 : Rat))) = N3.frac (-26516581327) (523239232561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P02LogDown = ((q11EdgeS002G007082P02LogDown - (1 : Rat)) / (q11EdgeS002G007082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P02LogDown = N3.frac (-26516581327) (523239232561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt23 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26516581327 : Int) * 523239232561 = (-26516581327 : Int) * 523239232561 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P02LogDown = q11EdgeS002G007082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P02LogH0 : Rat := ((5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228 : Rat) / 5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465)
def q11EdgeS002G007082P02LogH1 : Rat := ((6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947 : Rat) / 19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665)
def q11EdgeS002G007082P02LogH2 : Rat := ((14247300655060670702198036699845154138367471700914782728339806031007249248 : Rat) / 71105801968455651865728718805749768759928131713246028795358305321237085865)
def q11EdgeS002G007082P02LogH3 : Rat := ((7435408921947892470209949199927857190179627929135 : Rat) / 51943885749758063201804502275908953025083315357813)
def q11EdgeS002G007082P02LogH4 : Rat := ((3017900401168709314534292 : Rat) / 27104150154611400019253379)
def q11EdgeS002G007082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P02LogP1 : Rat := ((703129085271405080929 : Rat) / 273779294491024242618721)
def q11EdgeS002G007082P02LogP2 : Rat := ((494390510554602837509578157884077039503041 : Rat) / 74955102092002977203181099965236584451779675841)
def q11EdgeS002G007082P02LogP3 : Rat := ((347620347453120832204114980676756721608460741354278572546605089 : Rat) / 20521154969251270379719687967027350291465550277993081903422310338019361)
def q11EdgeS002G007082P02LogP4 : Rat := ((244421976926440859675199258096014290209553158544244564108177869127335516804248247681 : Rat) / 5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281)
def q11EdgeS002G007082P02LogP5 : Rat := ((171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649 : Rat) / 1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601)
def q11EdgeS002G007082P02LogP6 : Rat := ((120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921 : Rat) / 421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321)
theorem q11EdgeS002G007082P02LogH6_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 6 0 = q11EdgeS002G007082P02LogH6 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P02LogH5_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 5 1 = q11EdgeS002G007082P02LogH5 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (703129085271405080929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 273779294491024242618721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH6)) = q11EdgeS002G007082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 5 0 q11EdgeS002G007082P02LogH6 q11EdgeS002G007082P02LogH5 q11EdgeS002G007082P02LogH6_exact hBridge32
theorem q11EdgeS002G007082P02LogH4_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 4 2 = q11EdgeS002G007082P02LogH4 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH4 = N3.frac (3017900401168709314534292) (27104150154611400019253379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3011572239401266668805931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (703129085271405080929 : Int) * (1 : Int) * (3011572239401266668805931 : Int) = (703129085271405080929 : Int) * 273779294491024242618721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH5) = N3.frac (703129085271405080929) (3011572239401266668805931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3011572239401266668805931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27104150154611400019253379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3011572239401266668805931 + (703129085271405080929 : Int) * 9) * (27104150154611400019253379 : Int) = (3017900401168709314534292 : Int) * 9 * 3011572239401266668805931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH5)) = N3.frac (3017900401168709314534292) (27104150154611400019253379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27104150154611400019253379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27104150154611400019253379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3017900401168709314534292 : Int) * 27104150154611400019253379 = (3017900401168709314534292 : Int) * 27104150154611400019253379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH5)) = q11EdgeS002G007082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 4 1 q11EdgeS002G007082P02LogH5 q11EdgeS002G007082P02LogH4 q11EdgeS002G007082P02LogH5_exact hBridge32
theorem q11EdgeS002G007082P02LogH3_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 3 3 = q11EdgeS002G007082P02LogH3 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH3 = N3.frac (7435408921947892470209949199927857190179627929135) (51943885749758063201804502275908953025083315357813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P02LogH4 = N3.frac (3017900401168709314534292) (27104150154611400019253379) := rfl
  have hInt19 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27104150154611400019253379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7420555107108294743114928896558421860726187908259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (703129085271405080929 : Int) * (3017900401168709314534292 : Int) * (7420555107108294743114928896558421860726187908259 : Int) = (2121973548513961013574329052776475636205717268 : Int) * 273779294491024242618721 * 27104150154611400019253379 := rfl
  have hBridge23 : ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH4) = N3.frac (2121973548513961013574329052776475636205717268) (7420555107108294743114928896558421860726187908259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7420555107108294743114928896558421860726187908259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51943885749758063201804502275908953025083315357813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7420555107108294743114928896558421860726187908259 + (2121973548513961013574329052776475636205717268 : Int) * 7) * (51943885749758063201804502275908953025083315357813 : Int) = (7435408921947892470209949199927857190179627929135 : Int) * 7 * 7420555107108294743114928896558421860726187908259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH4)) = N3.frac (7435408921947892470209949199927857190179627929135) (51943885749758063201804502275908953025083315357813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51943885749758063201804502275908953025083315357813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51943885749758063201804502275908953025083315357813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7435408921947892470209949199927857190179627929135 : Int) * 51943885749758063201804502275908953025083315357813 = (7435408921947892470209949199927857190179627929135 : Int) * 51943885749758063201804502275908953025083315357813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH4)) = q11EdgeS002G007082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 3 2 q11EdgeS002G007082P02LogH4 q11EdgeS002G007082P02LogH3 q11EdgeS002G007082P02LogH4_exact hBridge32
theorem q11EdgeS002G007082P02LogH2_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 2 4 = q11EdgeS002G007082P02LogH2 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH2 = N3.frac (14247300655060670702198036699845154138367471700914782728339806031007249248) (71105801968455651865728718805749768759928131713246028795358305321237085865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P02LogH3 = N3.frac (7435408921947892470209949199927857190179627929135) (51943885749758063201804502275908953025083315357813) := rfl
  have hInt19 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51943885749758063201804502275908953025083315357813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14221160393691130373145743761149953751985626342649205759071661064247417173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (703129085271405080929 : Int) * (7435408921947892470209949199927857190179627929135 : Int) * (14221160393691130373145743761149953751985626342649205759071661064247417173 : Int) = (5228052273908065810458587739040077276369071653115393853628993351966415 : Int) * 273779294491024242618721 * 51943885749758063201804502275908953025083315357813 := rfl
  have hBridge23 : ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH3) = N3.frac (5228052273908065810458587739040077276369071653115393853628993351966415) (14221160393691130373145743761149953751985626342649205759071661064247417173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14221160393691130373145743761149953751985626342649205759071661064247417173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71105801968455651865728718805749768759928131713246028795358305321237085865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14221160393691130373145743761149953751985626342649205759071661064247417173 + (5228052273908065810458587739040077276369071653115393853628993351966415 : Int) * 5) * (71105801968455651865728718805749768759928131713246028795358305321237085865 : Int) = (14247300655060670702198036699845154138367471700914782728339806031007249248 : Int) * 5 * 14221160393691130373145743761149953751985626342649205759071661064247417173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH3)) = N3.frac (14247300655060670702198036699845154138367471700914782728339806031007249248) (71105801968455651865728718805749768759928131713246028795358305321237085865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71105801968455651865728718805749768759928131713246028795358305321237085865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71105801968455651865728718805749768759928131713246028795358305321237085865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14247300655060670702198036699845154138367471700914782728339806031007249248 : Int) * 71105801968455651865728718805749768759928131713246028795358305321237085865 = (14247300655060670702198036699845154138367471700914782728339806031007249248 : Int) * 71105801968455651865728718805749768759928131713246028795358305321237085865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH3)) = q11EdgeS002G007082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 2 3 q11EdgeS002G007082P02LogH3 q11EdgeS002G007082P02LogH2 q11EdgeS002G007082P02LogH3_exact hBridge32
theorem q11EdgeS002G007082P02LogH1_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 1 5 = q11EdgeS002G007082P02LogH1 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH1 = N3.frac (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947) (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P02LogH2 = N3.frac (14247300655060670702198036699845154138367471700914782728339806031007249248) (71105801968455651865728718805749768759928131713246028795358305321237085865) := rfl
  have hInt19 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71105801968455651865728718805749768759928131713246028795358305321237085865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (703129085271405080929 : Int) * (14247300655060670702198036699845154138367471700914782728339806031007249248 : Int) * (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) = (10017691477179499797629349078893620279700669911519707763679265273377125269770862845539114391392 : Int) * 273779294491024242618721 * 71105801968455651865728718805749768759928131713246028795358305321237085865 := rfl
  have hBridge23 : ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH2) = N3.frac (10017691477179499797629349078893620279700669911519707763679265273377125269770862845539114391392) (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 + (10017691477179499797629349078893620279700669911519707763679265273377125269770862845539114391392 : Int) * 3) * (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) = (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947 : Int) * 3 * 19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH2)) = N3.frac (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947) (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947 : Int) * 19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 = (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947 : Int) * 19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH2)) = q11EdgeS002G007082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 1 4 q11EdgeS002G007082P02LogH2 q11EdgeS002G007082P02LogH1 q11EdgeS002G007082P02LogH2_exact hBridge32
theorem q11EdgeS002G007082P02LogH0_exact : hsum (q11EdgeS002G007082P02LogY ^ 2) 0 6 = q11EdgeS002G007082P02LogH0 := by
  have hBridge1 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt2 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge6 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge8 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P02LogH0 = N3.frac (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228) (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P02LogH1 = N3.frac (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947) (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665) := rfl
  have hInt19 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (703129085271405080929 : Int) * (6499116457191269898286525581703184999945148492052453620357397111402381707201428171449429225550947 : Int) * (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) = (4569717809617232501601240170868789284529539035973143373133252492068118121529232336810813090110508811185007565147589763 : Int) * 273779294491024242618721 * 19467296297142271195466688697872874138996343466422801737781153538387013745794971925811670333478665 := rfl
  have hBridge23 : ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH1) = N3.frac (4569717809617232501601240170868789284529539035973143373133252492068118121529232336810813090110508811185007565147589763) (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 + (4569717809617232501601240170868789284529539035973143373133252492068118121529232336810813090110508811185007565147589763 : Int) * 1) * (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) = (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228 : Int) * 1 * 5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH1)) = N3.frac (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228) (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228 : Int) * 5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 = (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228 : Int) * 5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P02LogY ^ 2) * q11EdgeS002G007082P02LogH1)) = q11EdgeS002G007082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 0 5 q11EdgeS002G007082P02LogH1 q11EdgeS002G007082P02LogH0 q11EdgeS002G007082P02LogH1_exact hBridge32
theorem q11EdgeS002G007082P02LogP0_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P02LogP0 := by
  have hBridge1 : q11EdgeS002G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P02LogP1_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P02LogP1 := by
  have hBridge1 : q11EdgeS002G007082P02LogP1 = N3.frac (703129085271405080929) (273779294491024242618721) := rfl
  have hBridge2 : q11EdgeS002G007082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt4 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge8 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge10 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (703129085271405080929 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 1 * 273779294491024242618721 := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogP0 * (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703129085271405080929 : Int) * 273779294491024242618721 = (703129085271405080929 : Int) * 273779294491024242618721 := rfl
  have hBridge19 : (q11EdgeS002G007082P02LogP0 * (q11EdgeS002G007082P02LogY ^ 2)) = q11EdgeS002G007082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 0 q11EdgeS002G007082P02LogP0 q11EdgeS002G007082P02LogP1 q11EdgeS002G007082P02LogP0_exact hBridge19
theorem q11EdgeS002G007082P02LogP2_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P02LogP2 := by
  have hBridge1 : q11EdgeS002G007082P02LogP2 = N3.frac (494390510554602837509578157884077039503041) (74955102092002977203181099965236584451779675841) := rfl
  have hBridge2 : q11EdgeS002G007082P02LogP1 = N3.frac (703129085271405080929) (273779294491024242618721) := rfl
  have hBridge3 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt4 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge8 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge10 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge9.trans hBridge8
  have hInt11 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74955102092002977203181099965236584451779675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703129085271405080929 : Int) * (703129085271405080929 : Int) * (74955102092002977203181099965236584451779675841 : Int) = (494390510554602837509578157884077039503041 : Int) * 273779294491024242618721 * 273779294491024242618721 := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogP1 * (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (494390510554602837509578157884077039503041) (74955102092002977203181099965236584451779675841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74955102092002977203181099965236584451779675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74955102092002977203181099965236584451779675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (494390510554602837509578157884077039503041 : Int) * 74955102092002977203181099965236584451779675841 = (494390510554602837509578157884077039503041 : Int) * 74955102092002977203181099965236584451779675841 := rfl
  have hBridge19 : (q11EdgeS002G007082P02LogP1 * (q11EdgeS002G007082P02LogY ^ 2)) = q11EdgeS002G007082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 1 q11EdgeS002G007082P02LogP1 q11EdgeS002G007082P02LogP2 q11EdgeS002G007082P02LogP1_exact hBridge19
theorem q11EdgeS002G007082P02LogP3_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P02LogP3 := by
  have hBridge1 : q11EdgeS002G007082P02LogP3 = N3.frac (347620347453120832204114980676756721608460741354278572546605089) (20521154969251270379719687967027350291465550277993081903422310338019361) := rfl
  have hBridge2 : q11EdgeS002G007082P02LogP2 = N3.frac (494390510554602837509578157884077039503041) (74955102092002977203181099965236584451779675841) := rfl
  have hBridge3 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt4 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge8 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge10 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge9.trans hBridge8
  have hInt11 : (74955102092002977203181099965236584451779675841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20521154969251270379719687967027350291465550277993081903422310338019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494390510554602837509578157884077039503041 : Int) * (703129085271405080929 : Int) * (20521154969251270379719687967027350291465550277993081903422310338019361 : Int) = (347620347453120832204114980676756721608460741354278572546605089 : Int) * 74955102092002977203181099965236584451779675841 * 273779294491024242618721 := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogP2 * (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (347620347453120832204114980676756721608460741354278572546605089) (20521154969251270379719687967027350291465550277993081903422310338019361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20521154969251270379719687967027350291465550277993081903422310338019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20521154969251270379719687967027350291465550277993081903422310338019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347620347453120832204114980676756721608460741354278572546605089 : Int) * 20521154969251270379719687967027350291465550277993081903422310338019361 = (347620347453120832204114980676756721608460741354278572546605089 : Int) * 20521154969251270379719687967027350291465550277993081903422310338019361 := rfl
  have hBridge19 : (q11EdgeS002G007082P02LogP2 * (q11EdgeS002G007082P02LogY ^ 2)) = q11EdgeS002G007082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 2 q11EdgeS002G007082P02LogP2 q11EdgeS002G007082P02LogP3 q11EdgeS002G007082P02LogP2_exact hBridge19
theorem q11EdgeS002G007082P02LogP4_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P02LogP4 := by
  have hBridge1 : q11EdgeS002G007082P02LogP4 = N3.frac (244421976926440859675199258096014290209553158544244564108177869127335516804248247681) (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281) := rfl
  have hBridge2 : q11EdgeS002G007082P02LogP3 = N3.frac (347620347453120832204114980676756721608460741354278572546605089) (20521154969251270379719687967027350291465550277993081903422310338019361) := rfl
  have hBridge3 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt4 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge8 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge10 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge9.trans hBridge8
  have hInt11 : (20521154969251270379719687967027350291465550277993081903422310338019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347620347453120832204114980676756721608460741354278572546605089 : Int) * (703129085271405080929 : Int) * (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 : Int) = (244421976926440859675199258096014290209553158544244564108177869127335516804248247681 : Int) * 20521154969251270379719687967027350291465550277993081903422310338019361 * 273779294491024242618721 := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogP3 * (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (244421976926440859675199258096014290209553158544244564108177869127335516804248247681) (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244421976926440859675199258096014290209553158544244564108177869127335516804248247681 : Int) * 5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 = (244421976926440859675199258096014290209553158544244564108177869127335516804248247681 : Int) * 5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 := rfl
  have hBridge19 : (q11EdgeS002G007082P02LogP3 * (q11EdgeS002G007082P02LogY ^ 2)) = q11EdgeS002G007082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 3 q11EdgeS002G007082P02LogP3 q11EdgeS002G007082P02LogP4 q11EdgeS002G007082P02LogP3_exact hBridge19
theorem q11EdgeS002G007082P02LogP5_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P02LogP5 := by
  have hBridge1 : q11EdgeS002G007082P02LogP5 = N3.frac (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649) (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601) := rfl
  have hBridge2 : q11EdgeS002G007082P02LogP4 = N3.frac (244421976926440859675199258096014290209553158544244564108177869127335516804248247681) (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281) := rfl
  have hBridge3 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt4 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge8 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge10 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge9.trans hBridge8
  have hInt11 : (5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244421976926440859675199258096014290209553158544244564108177869127335516804248247681 : Int) * (703129085271405080929 : Int) * (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 : Int) = (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649 : Int) * 5618267329622589089600775958982070458584803309212929794453435364613856780893209790999039057281 * 273779294491024242618721 := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogP4 * (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649) (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649 : Int) * 1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 = (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649 : Int) * 1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 := rfl
  have hBridge19 : (q11EdgeS002G007082P02LogP4 * (q11EdgeS002G007082P02LogY ^ 2)) = q11EdgeS002G007082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 4 q11EdgeS002G007082P02LogP4 q11EdgeS002G007082P02LogP5 q11EdgeS002G007082P02LogP4_exact hBridge19
theorem q11EdgeS002G007082P02LogP6_exact : (q11EdgeS002G007082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P02LogP6 := by
  have hBridge1 : q11EdgeS002G007082P02LogP6 = N3.frac (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921) (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321) := rfl
  have hBridge2 : q11EdgeS002G007082P02LogP5 = N3.frac (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649) (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601) := rfl
  have hBridge3 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hInt4 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge8 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge10 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge9.trans hBridge8
  have hInt11 : (1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171860201056516840398583103737809157319717087512738879741235209885701513699804461049187936997868241575649 : Int) * (703129085271405080929 : Int) * (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 : Int) = (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921 : Int) * 1538165265766043187760439118152393250787479629759720668628445207198861331649592296737502969684126970540514050561957601 * 273779294491024242618721 := rfl
  have hBridge15 : (q11EdgeS002G007082P02LogP5 * (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921) (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921 : Int) * 421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 = (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921 : Int) * 421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 := rfl
  have hBridge19 : (q11EdgeS002G007082P02LogP5 * (q11EdgeS002G007082P02LogY ^ 2)) = q11EdgeS002G007082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02LogY ^ 2) 5 q11EdgeS002G007082P02LogP5 q11EdgeS002G007082P02LogP6 q11EdgeS002G007082P02LogP5_exact hBridge19
def q11EdgeS002G007082P02LogPositive : QI := ⟨((176588711601 : Rat) / 137438953472), ((706354846405 : Rat) / 549755813888)⟩
theorem q11EdgeS002G007082P02LogPositive_exact : logPos q11EdgeS002G007082P02LogArgument q11EdgeS002G007082P02LogK = q11EdgeS002G007082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P02LogArgument q11EdgeS002G007082P02LogK q11EdgeS002G007082P02LogDown q11EdgeS002G007082P02LogUp q11EdgeS002G007082P02LogY q11EdgeS002G007082P02LogH0 q11EdgeS002G007082P02LogP6 q11EdgeS002G007082P02LogPositive
    q11EdgeS002G007082P02LogDown_exact q11EdgeS002G007082P02LogUp_exact q11EdgeS002G007082P02LogY_exact q11EdgeS002G007082P02LogH0_exact q11EdgeS002G007082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02LogDown = N3.frac (248361325617) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082P02LogUp = N3.frac (993445302469) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P02LogY = N3.frac (-26516581327) (523239232561) := rfl
  have hBridge7 : q11EdgeS002G007082P02LogH0 = N3.frac (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228) (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465) := rfl
  have hBridge8 : q11EdgeS002G007082P02LogP6 = N3.frac (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921) (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (248361325617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248361325616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (523239232561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523239232560 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26516581327 : Int) * 1 < (0 : Int) * 523239232561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26516581326 rfl
  have hBridge16 : q11EdgeS002G007082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082P02LogY) = N3.frac (26516581327) (523239232561) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26516581327) (523239232561))
  have hInt18 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26516581327 : Int) * (5334312363688956878091522784568911403263146456153405260170695895436122632287366540532258603045610461734066192762330677228 : Int) * (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) = (-141447727615379826789709888466295039860484916186503610169305851613517033912593270906682277114654339698933387646783600184783248921556 : Int) * 523239232561 * 5329742645879339645589921544398042613978616917117432116797562642944054514165837308195447789955499952922881185197183087465 := rfl
  have hBridge22 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0) = N3.frac (-141447727615379826789709888466295039860484916186503610169305851613517033912593270906682277114654339698933387646783600184783248921556) (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141447727615379826789709888466295039860484916186503610169305851613517033912593270906682277114654339698933387646783600184783248921556 : Int) * (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) = (-282895455230759653579419776932590079720969832373007220338611703227034067825186541813364554229308679397866775293567200369566497843112 : Int) * 1 * 2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) = N3.frac (-282895455230759653579419776932590079720969832373007220338611703227034067825186541813364554229308679397866775293567200369566497843112) (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220345355155350650223864368605888974677011917144878222333331050895682746992055968913046432700426364157823012522603206743264319395284097244709567015380081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26516581327 : Int) * (120839905963428451052764937398854656577725824941212123220158820871331000628311595542066886096878823940282023056482939320697921 : Int) * (220345355155350650223864368605888974677011917144878222333331050895682746992055968913046432700426364157823012522603206743264319395284097244709567015380081 : Int) = (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * 523239232561 * 421117801272026107763757519907110111363215105151202707107991344594167592300739310068270415457162549092562735207278020567045992944908410848321 := rfl
  have hBridge32 : ((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) = N3.frac (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167) (220345355155350650223864368605888974677011917144878222333331050895682746992055968913046432700426364157823012522603206743264319395284097244709567015380081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (523239232561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26516581327 : Int) * (-26516581327 : Int) * (273779294491024242618721 : Int) = (703129085271405080929 : Int) * 523239232561 * 523239232561 := rfl
  have hBridge37 : (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) = N3.frac (703129085271405080929) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082P02LogY ^ 2) = (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogY) := pow_two q11EdgeS002G007082P02LogY
  have hBridge39 : (q11EdgeS002G007082P02LogY ^ 2) = N3.frac (703129085271405080929) (273779294491024242618721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 273779294491024242618721 - (703129085271405080929 : Int) * 1) * (273779294491024242618721 : Int) = (273076165405752837537792 : Int) * 1 * 273779294491024242618721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2)) = N3.frac (273076165405752837537792) (273779294491024242618721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (220345355155350650223864368605888974677011917144878222333331050895682746992055968913046432700426364157823012522603206743264319395284097244709567015380081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (273779294491024242618721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (219779456889368874344782077739193386517666170435871456494196177442497032846874864025034125449861347754590170325734182342281832611909839740560291777216512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (273076165405752837537792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * 273779294491024242618721 * (219779456889368874344782077739193386517666170435871456494196177442497032846874864025034125449861347754590170325734182342281832611909839740560291777216512 : Int) = (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * 220345355155350650223864368605888974677011917144878222333331050895682746992055968913046432700426364157823012522603206743264319395284097244709567015380081 * (273076165405752837537792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))) = N3.frac (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167) (219779456889368874344782077739193386517666170435871456494196177442497032846874864025034125449861347754590170325734182342281832611909839740560291777216512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (219779456889368874344782077739193386517666170435871456494196177442497032846874864025034125449861347754590170325734182342281832611909839740560291777216512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * (109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 : Int) = (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * 1 * 219779456889368874344782077739193386517666170435871456494196177442497032846874864025034125449861347754590170325734182342281832611909839740560291777216512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2)))) = N3.frac (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167) (109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G007082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G007082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((993445302469 : Int) * 274877906944 - (248361325617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G007082P02LogUp - q11EdgeS002G007082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993445302468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (248361325617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (993445302468 : Int) = (1 : Int) * 1099511627776 * (248361325617 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082P02LogUp - q11EdgeS002G007082P02LogDown) / q11EdgeS002G007082P02LogDown) = N3.frac (1) (993445302468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-282895455230759653579419776932590079720969832373007220338611703227034067825186541813364554229308679397866775293567200369566497843112 : Int) * 109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 - (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * 2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865) * (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) = (-12875334354188448688025446996082418551209602381513775700530298046027227159862177656456320938385405757684266888500599167618260019492573457950733021548762669 : Int) * 2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 * 109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) = N3.frac (-12875334354188448688025446996082418551209602381513775700530298046027227159862177656456320938385405757684266888500599167618260019492573457950733021548762669) (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12875334354188448688025446996082418551209602381513775700530298046027227159862177656456320938385405757684266888500599167618260019492573457950733021548762669 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680) * (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 : Int) = (15552215644959665053831152046344265892222764518980655330136982974756060432671181929593730014172897723942886952304800111438803508253368366933063436714208075710425094841187 : Int) * 126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogK : Rat) * L2.lo)) = N3.frac (15552215644959665053831152046344265892222764518980655330136982974756060432671181929593730014172897723942886952304800111438803508253368366933063436714208075710425094841187) (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-282895455230759653579419776932590079720969832373007220338611703227034067825186541813364554229308679397866775293567200369566497843112 : Int) * 109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 + (3204261194026282810086280230750793337795922333761816259325686499491073480896912521888347234861532935876602855693318975085292556596321167 : Int) * 2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865) * (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) = (-12875334354188441286182088795369127251902269347181165391949707056231668117526363832076580066517480195602154358359517292665663367925741010924927284046866899 : Int) * 2788730451777539265163932277007031706048745886576736925108170394289369945649880416224168137410059319708439980159560192144195138947865 * 109889728444684437172391038869596693258833085217935728247098088721248516423437432012517062724930673877295085162867091171140916305954919870280145888608256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) = N3.frac (-12875334354188441286182088795369127251902269347181165391949707056231668117526363832076580066517480195602154358359517292665663367925741010924927284046866899) (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993445302468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12875334354188441286182088795369127251902269347181165391949707056231668117526363832076580066517480195602154358359517292665663367925741010924927284046866899 : Int) * 993445302468 + (1 : Int) * 126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680) * (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) = (-12875334354060681221246154542449287665678226531826344602993316544362492724397102295255123705408214382749019009884127874319378569131044539052679219790621139 : Int) * 126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 * 993445302468 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogUp - q11EdgeS002G007082P02LogDown) / q11EdgeS002G007082P02LogDown)) = N3.frac (-12875334354060681221246154542449287665678226531826344602993316544362492724397102295255123705408214382749019009884127874319378569131044539052679219790621139) (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12875334354060681221246154542449287665678226531826344602993316544362492724397102295255123705408214382749019009884127874319378569131044539052679219790621139 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680) * (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 : Int) = (15552215644971849909009330616742630143874490206911353673315244343366267605800823648090747045452970111913254602671684452674482476405200174975912912424590288816613595913373 : Int) * 126922636353610524934111649894384180713952213426715766125398292473042036469070233974457207447294928328275823363111490302667758333377932450173568501342535680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogUp - q11EdgeS002G007082P02LogDown) / q11EdgeS002G007082P02LogDown)) + ((q11EdgeS002G007082P02LogK : Rat) * L2.hi)) = N3.frac (15552215644971849909009330616742630143874490206911353673315244343366267605800823648090747045452970111913254602671684452674482476405200174975912912424590288816613595913373) (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412709692808 : Int) * 12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 ≤ (15552215644959665053831152046344265892222764518980655330136982974756060432671181929593730014172897723942886952304800111438803508253368366933063436714208075710425094841187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7610600765672514865177545627004841739284475800011453863301863665824027844782856072429392496279353833961357270939961246317566153670623483720476336990143641752698578010112 rfl
  have hInt115 : (15552215644959665053831152046344265892222764518980655330136982974756060432671181929593730014172897723942886952304800111438803508253368366933063436714208075710425094841187 : Int) * 1099511627776 < ((1412709692808 : Int)+1) * 12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4493685080428342386381869226509274616034758421133772245763983013199909043823237713281629637289879900958746122911461092422568880259004168464350370977856358247301421989887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogK : Rat) * L2.lo))) = N3.frac (1412709692808) 1099511627776 := root129_rdn_cert (1412709692808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412709692810 : Int)-1) * 12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 < (15552215644971849909009330616742630143874490206911353673315244343366267605800823648090747045452970111913254602671684452674482476405200174975912912424590288816613595913373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8903704870745600067124217874847733160080773967222650492422456763163905136509926549865870611120456207106699514655360428766084697107591627206170704524783594725448716648447 rfl
  have hInt119 : (15552215644971849909009330616742630143874490206911353673315244343366267605800823648090747045452970111913254602671684452674482476405200174975912912424590288816613595913373 : Int) * 1099511627776 ≤ (1412709692810 : Int) * 12104285846100857251559414853514116355319234221145226109065846679023936888606093785711022133569233734920103393851422338740135033929627652184826707968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3200580975355257184435196978666383195238460253922575616643389915860031752096167235845151522448777527813403879196061909974050336822036024978656003443216405274551283351552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogUp - q11EdgeS002G007082P02LogDown) / q11EdgeS002G007082P02LogDown)) + ((q11EdgeS002G007082P02LogK : Rat) * L2.hi))) = N3.frac (1412709692810) 1099511627776 := root129_rup_cert (1412709692810 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082P02LogPositive.lo = N3.frac (176588711601) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G007082P02LogPositive.hi = N3.frac (706354846405) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412709692808 : Int) * 137438953472 = (176588711601 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogK : Rat) * L2.lo))) = q11EdgeS002G007082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412709692810 : Int) * 549755813888 = (706354846405 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082P02LogY * q11EdgeS002G007082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P02LogY) * q11EdgeS002G007082P02LogP6) / ((1 : Rat) - (q11EdgeS002G007082P02LogY ^ 2))))) + ((q11EdgeS002G007082P02LogUp - q11EdgeS002G007082P02LogDown) / q11EdgeS002G007082P02LogDown)) + ((q11EdgeS002G007082P02LogK : Rat) * L2.hi))) = q11EdgeS002G007082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082P02LogValue : QI := ⟨((176588711601 : Rat) / 137438953472), ((706354846405 : Rat) / 549755813888)⟩
theorem q11EdgeS002G007082P02LogValue_exact : logI q11EdgeS002G007082P02LogArgument = q11EdgeS002G007082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P02LogArgument q11EdgeS002G007082P02LogK q11EdgeS002G007082P02LogPositive q11EdgeS002G007082P02LogValue q11EdgeS002G007082P02LogK_exact q11EdgeS002G007082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02LogArgument = N3.frac (5698219759648869555021783334317517907483801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (5698219759648869555021783334317517907483801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5698219759648869555021783334317517907483800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P02LogPositive.lo = N3.frac (176588711601) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G007082P02LogPositive.hi = N3.frac (706354846405) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G007082P02LogValue.lo = N3.frac (176588711601) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G007082P02LogValue.hi = N3.frac (706354846405) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176588711601 : Int) * 137438953472 = (176588711601 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G007082P02LogPositive.lo = q11EdgeS002G007082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706354846405 : Int) * 549755813888 = (706354846405 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G007082P02LogPositive.hi = q11EdgeS002G007082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P02AtanMagnitude : Rat := ((2379328374786115969349 : Rat) / 192396061775000000000)
def q11EdgeS002G007082P02AtanReduced : Rat := ((192396061775000000000 : Rat) / 2379328374786115969349)
def q11EdgeS002G007082P02AtanRatio : Rat := ((192396061775000000000 : Rat) / 2379328374786115969349)
def q11EdgeS002G007082P02AtanDown : Rat := ((11113519959 : Rat) / 137438953472)
def q11EdgeS002G007082P02AtanUp : Rat := ((88908159673 : Rat) / 1099511627776)
def q11EdgeS002G007082P02AtanIndex : Nat := 0
theorem q11EdgeS002G007082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P02AtanArgument = q11EdgeS002G007082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P02AtanArgument = N3.frac (2379328374786115969349) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (2379328374786115969349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379328374786115969349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P02AtanMagnitude = N3.frac (2379328374786115969349) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2379328374786115969349 : Int) * 192396061775000000000 = (2379328374786115969349 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082P02AtanArgument = q11EdgeS002G007082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P02AtanMagnitude = q11EdgeS002G007082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P02AtanMagnitude = N3.frac (2379328374786115969349) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (2379328374786115969349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186932313011115969348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (2379328374786115969349 : Int) = (192396061775000000000 : Int) * 1 * (2379328374786115969349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P02AtanMagnitude) = N3.frac (192396061775000000000) (2379328374786115969349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P02AtanReduced = N3.frac (192396061775000000000) (2379328374786115969349) := rfl
  have hInt14 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 2379328374786115969349 = (192396061775000000000 : Int) * 2379328374786115969349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P02AtanMagnitude) = q11EdgeS002G007082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P02AtanIndex_exact : atIdx q11EdgeS002G007082P02AtanReduced = q11EdgeS002G007082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P02AtanReduced = N3.frac (192396061775000000000) (2379328374786115969349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2379328374786115969349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379328374786115969348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 2379328374786115969349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840159880586115969348 rfl
  have hBridge13 : q11EdgeS002G007082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P02AtanIndex]
theorem q11EdgeS002G007082P02AtanRatio_exact : (q11EdgeS002G007082P02AtanReduced - (q11EdgeS002G007082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P02AtanReduced * ((q11EdgeS002G007082P02AtanIndex : Rat) / 4)) = q11EdgeS002G007082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P02AtanReduced = N3.frac (192396061775000000000) (2379328374786115969349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 2379328374786115969349) * (2379328374786115969349 : Int) = (192396061775000000000 : Int) * 2379328374786115969349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P02AtanReduced - ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (2379328374786115969349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2379328374786115969349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P02AtanReduced * ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P02AtanReduced * ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (2379328374786115969349 : Int) = (192396061775000000000 : Int) * 2379328374786115969349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P02AtanReduced - ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P02AtanReduced * ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (2379328374786115969349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P02AtanRatio = N3.frac (192396061775000000000) (2379328374786115969349) := rfl
  have hInt35 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2379328374786115969349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 2379328374786115969349 = (192396061775000000000 : Int) * 2379328374786115969349 := rfl
  have hBridge38 : ((q11EdgeS002G007082P02AtanReduced - ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P02AtanReduced * ((q11EdgeS002G007082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P02AtanDown_exact : rdn q11EdgeS002G007082P02AtanRatio = q11EdgeS002G007082P02AtanDown := by
  have hBridge1 : q11EdgeS002G007082P02AtanRatio = N3.frac (192396061775000000000) (2379328374786115969349) := rfl
  have hInt2 : 0 < (2379328374786115969349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88908159672 : Int) * 2379328374786115969349 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2317844410810050106472 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((88908159672 : Int)+1) * 2379328374786115969349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61483963976065862876 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P02AtanRatio) = N3.frac (88908159672) 1099511627776 := root129_rdn_cert (88908159672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88908159672 : Int) * 137438953472 = (11113519959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P02AtanRatio) = q11EdgeS002G007082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P02AtanUp_exact : rup q11EdgeS002G007082P02AtanRatio = q11EdgeS002G007082P02AtanUp := by
  have hBridge1 : q11EdgeS002G007082P02AtanRatio = N3.frac (192396061775000000000) (2379328374786115969349) := rfl
  have hInt2 : 0 < (2379328374786115969349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88908159673 : Int)-1) * 2379328374786115969349 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2317844410810050106471 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (88908159673 : Int) * 2379328374786115969349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61483963976065862877 rfl
  have hBridge5 : (rup q11EdgeS002G007082P02AtanRatio) = N3.frac (88908159673) 1099511627776 := root129_rup_cert (88908159673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P02AtanUp = N3.frac (88908159673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88908159673 : Int) * 1099511627776 = (88908159673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P02AtanRatio) = q11EdgeS002G007082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P02AtanH0 : Rat := ((923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G007082P02AtanH1 : Rat := ((48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G007082P02AtanH2 : Rat := ((516567386400366194199917969206559155682861089973194852516993706011853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G007082P02AtanH3 : Rat := ((3905077450195394727706993184727820118538445031 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G007082P02AtanH4 : Rat := ((206672532313352567147495 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G007082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P02AtanP1 : Rat := ((123510325879091361681 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G007082P02AtanP2 : Rat := ((15254800598759345344627334832154755145761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G007082P02AtanP3 : Rat := ((1884125393173324770837646147235826253441208766731179124984241 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G007082P02AtanP4 : Rat := ((232708941307908481239195772321808382756441978536577948184326174049443508356269121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G007082P02AtanP5 : Rat := ((28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G007082P02AtanP6 : Rat := ((3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G007082P02AtanH6_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 6 0 = q11EdgeS002G007082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P02AtanH5_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 5 1 = q11EdgeS002G007082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-123510325879091361681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH6)) = q11EdgeS002G007082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P02AtanDown ^ 2) 5 0 q11EdgeS002G007082P02AtanH6 q11EdgeS002G007082P02AtanH5 q11EdgeS002G007082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d548595c80279d95 : q11EdgeS002G007082P02AtanH4 = N3.frac (206672532313352567147495) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanH4_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 4 2 = q11EdgeS002G007082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH4 = N3.frac (206672532313352567147495) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d548595c80279d95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-123510325879091361681 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-123510325879091361681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH5) = N3.frac (-123510325879091361681) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-123510325879091361681 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206672532313352567147495 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH5)) = N3.frac (206672532313352567147495) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206672532313352567147495 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206672532313352567147495 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH5)) = q11EdgeS002G007082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P02AtanDown ^ 2) 4 1 q11EdgeS002G007082P02AtanH5 q11EdgeS002G007082P02AtanH4 q11EdgeS002G007082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ca3f0fbee0fec8a : q11EdgeS002G007082P02AtanH3 = N3.frac (3905077450195394727706993184727820118538445031) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanH3_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 3 3 = q11EdgeS002G007082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH3 = N3.frac (3905077450195394727706993184727820118538445031) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0ca3f0fbee0fec8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P02AtanH4 = N3.frac (206672532313352567147495) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d548595c80279d95
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-123510325879091361681 : Int) * (206672532313352567147495 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2836243535142135029041890179755929502015455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH4) = N3.frac (-2836243535142135029041890179755929502015455) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2836243535142135029041890179755929502015455 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3905077450195394727706993184727820118538445031 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH4)) = N3.frac (3905077450195394727706993184727820118538445031) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3905077450195394727706993184727820118538445031 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3905077450195394727706993184727820118538445031 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH4)) = q11EdgeS002G007082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P02AtanDown ^ 2) 3 2 q11EdgeS002G007082P02AtanH4 q11EdgeS002G007082P02AtanH3 q11EdgeS002G007082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8b5012c73038e382 : q11EdgeS002G007082P02AtanH2 = N3.frac (516567386400366194199917969206559155682861089973194852516993706011853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanH2_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 2 4 = q11EdgeS002G007082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH2 = N3.frac (516567386400366194199917969206559155682861089973194852516993706011853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8b5012c73038e382
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P02AtanH3 = N3.frac (3905077450195394727706993184727820118538445031) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0ca3f0fbee0fec8a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-123510325879091361681 : Int) * (3905077450195394727706993184727820118538445031 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-482317388456724369484414243713746956930788032142233548850158257111 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH3) = N3.frac (-482317388456724369484414243713746956930788032142233548850158257111) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-482317388456724369484414243713746956930788032142233548850158257111 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516567386400366194199917969206559155682861089973194852516993706011853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH3)) = N3.frac (516567386400366194199917969206559155682861089973194852516993706011853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516567386400366194199917969206559155682861089973194852516993706011853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516567386400366194199917969206559155682861089973194852516993706011853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH3)) = q11EdgeS002G007082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P02AtanDown ^ 2) 2 3 q11EdgeS002G007082P02AtanH3 q11EdgeS002G007082P02AtanH2 q11EdgeS002G007082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_544da880415c8a45 : q11EdgeS002G007082P02AtanH1 = N3.frac (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanH1_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 1 5 = q11EdgeS002G007082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH1 = N3.frac (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_544da880415c8a45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P02AtanH2 = N3.frac (516567386400366194199917969206559155682861089973194852516993706011853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8b5012c73038e382
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-123510325879091361681 : Int) * (516567386400366194199917969206559155682861089973194852516993706011853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-63801406232819735875338182046287685338410085478367562501208679341582385092691449696004893 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH2) = N3.frac (-63801406232819735875338182046287685338410085478367562501208679341582385092691449696004893) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-63801406232819735875338182046287685338410085478367562501208679341582385092691449696004893 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH2)) = N3.frac (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH2)) = q11EdgeS002G007082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P02AtanDown ^ 2) 1 4 q11EdgeS002G007082P02AtanH2 q11EdgeS002G007082P02AtanH1 q11EdgeS002G007082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1263f701c7400fb : q11EdgeS002G007082P02AtanH0 = N3.frac (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanH0_exact : hsum (-q11EdgeS002G007082P02AtanDown ^ 2) 0 6 = q11EdgeS002G007082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge8 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (-123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P02AtanH0 = N3.frac (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a1263f701c7400fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P02AtanH1 = N3.frac (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_544da880415c8a45
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-123510325879091361681 : Int) * (48824773961850112243208459831211798944285727966151488343428503524565052870277215143449984681 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2010121247667027330111668078135742942934052970735566058743006883177345765042707281153394580533124035446293469587 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH1) = N3.frac (-2010121247667027330111668078135742942934052970735566058743006883177345765042707281153394580533124035446293469587) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2010121247667027330111668078135742942934052970735566058743006883177345765042707281153394580533124035446293469587 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH1)) = N3.frac (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P02AtanDown ^ 2)) * q11EdgeS002G007082P02AtanH1)) = q11EdgeS002G007082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P02AtanDown ^ 2) 0 5 q11EdgeS002G007082P02AtanH1 q11EdgeS002G007082P02AtanH0 q11EdgeS002G007082P02AtanH1_exact hBridge33
theorem q11EdgeS002G007082P02AtanP0_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3702e0a907977ef0 : q11EdgeS002G007082P02AtanP1 = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanP1_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP1 = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3702e0a907977ef0
  have hBridge2 : q11EdgeS002G007082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge10 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (123510325879091361681 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02AtanP0 * (q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123510325879091361681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (123510325879091361681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P02AtanP0 * (q11EdgeS002G007082P02AtanDown ^ 2)) = q11EdgeS002G007082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02AtanDown ^ 2) 0 q11EdgeS002G007082P02AtanP0 q11EdgeS002G007082P02AtanP1 q11EdgeS002G007082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e605edf452b4e140 : q11EdgeS002G007082P02AtanP2 = N3.frac (15254800598759345344627334832154755145761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanP2_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP2 = N3.frac (15254800598759345344627334832154755145761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e605edf452b4e140
  have hBridge2 : q11EdgeS002G007082P02AtanP1 = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3702e0a907977ef0
  have hBridge3 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge10 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123510325879091361681 : Int) * (123510325879091361681 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (15254800598759345344627334832154755145761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02AtanP1 * (q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (15254800598759345344627334832154755145761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15254800598759345344627334832154755145761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (15254800598759345344627334832154755145761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P02AtanP1 * (q11EdgeS002G007082P02AtanDown ^ 2)) = q11EdgeS002G007082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02AtanDown ^ 2) 1 q11EdgeS002G007082P02AtanP1 q11EdgeS002G007082P02AtanP2 q11EdgeS002G007082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5734c4ec8f5bbef7 : q11EdgeS002G007082P02AtanP3 = N3.frac (1884125393173324770837646147235826253441208766731179124984241) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanP3_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP3 = N3.frac (1884125393173324770837646147235826253441208766731179124984241) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5734c4ec8f5bbef7
  have hBridge2 : q11EdgeS002G007082P02AtanP2 = N3.frac (15254800598759345344627334832154755145761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e605edf452b4e140
  have hBridge3 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge10 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15254800598759345344627334832154755145761 : Int) * (123510325879091361681 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1884125393173324770837646147235826253441208766731179124984241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02AtanP2 * (q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (1884125393173324770837646147235826253441208766731179124984241) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1884125393173324770837646147235826253441208766731179124984241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1884125393173324770837646147235826253441208766731179124984241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P02AtanP2 * (q11EdgeS002G007082P02AtanDown ^ 2)) = q11EdgeS002G007082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02AtanDown ^ 2) 2 q11EdgeS002G007082P02AtanP2 q11EdgeS002G007082P02AtanP3 q11EdgeS002G007082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e71f9e30bf09339 : q11EdgeS002G007082P02AtanP4 = N3.frac (232708941307908481239195772321808382756441978536577948184326174049443508356269121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanP4_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP4 = N3.frac (232708941307908481239195772321808382756441978536577948184326174049443508356269121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9e71f9e30bf09339
  have hBridge2 : q11EdgeS002G007082P02AtanP3 = N3.frac (1884125393173324770837646147235826253441208766731179124984241) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5734c4ec8f5bbef7
  have hBridge3 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge10 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1884125393173324770837646147235826253441208766731179124984241 : Int) * (123510325879091361681 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (232708941307908481239195772321808382756441978536577948184326174049443508356269121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02AtanP3 * (q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (232708941307908481239195772321808382756441978536577948184326174049443508356269121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232708941307908481239195772321808382756441978536577948184326174049443508356269121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (232708941307908481239195772321808382756441978536577948184326174049443508356269121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P02AtanP3 * (q11EdgeS002G007082P02AtanDown ^ 2)) = q11EdgeS002G007082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02AtanDown ^ 2) 3 q11EdgeS002G007082P02AtanP3 q11EdgeS002G007082P02AtanP4 q11EdgeS002G007082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd2c636096051ed0 : q11EdgeS002G007082P02AtanP5 = N3.frac (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanP5_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP5 = N3.frac (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cd2c636096051ed0
  have hBridge2 : q11EdgeS002G007082P02AtanP4 = N3.frac (232708941307908481239195772321808382756441978536577948184326174049443508356269121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9e71f9e30bf09339
  have hBridge3 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge10 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232708941307908481239195772321808382756441978536577948184326174049443508356269121 : Int) * (123510325879091361681 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02AtanP4 * (q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P02AtanP4 * (q11EdgeS002G007082P02AtanDown ^ 2)) = q11EdgeS002G007082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02AtanDown ^ 2) 4 q11EdgeS002G007082P02AtanP4 q11EdgeS002G007082P02AtanP5 q11EdgeS002G007082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8687bcb30419c0c2 : q11EdgeS002G007082P02AtanP6 = N3.frac (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanP6_exact : (q11EdgeS002G007082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P02AtanP6 = N3.frac (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8687bcb30419c0c2
  have hBridge2 : q11EdgeS002G007082P02AtanP5 = N3.frac (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cd2c636096051ed0
  have hBridge3 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11113519959 : Int) * (11113519959 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (123510325879091361681 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P02AtanDown ^ 2) = (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanDown) := pow_two q11EdgeS002G007082P02AtanDown
  have hBridge10 : (q11EdgeS002G007082P02AtanDown ^ 2) = N3.frac (123510325879091361681) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28741957175918121677822648444785811701689526742416785854469369798209691712797314503372848652782952401 : Int) * (123510325879091361681 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P02AtanP5 * (q11EdgeS002G007082P02AtanDown ^ 2)) = N3.frac (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P02AtanP5 * (q11EdgeS002G007082P02AtanDown ^ 2)) = q11EdgeS002G007082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P02AtanDown ^ 2) 5 q11EdgeS002G007082P02AtanP5 q11EdgeS002G007082P02AtanP6 q11EdgeS002G007082P02AtanP5_exact hBridge19
def q11EdgeS002G007082P02AtanSeries : QI := ⟨((2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Rat) / (5005 * 2 ^ 481)), ((2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G007082P02AtanShifted : QI := ⟨((2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Rat) / (5005 * 2 ^ 481)), ((2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G007082P02AtanPositive : QI := ⟨((888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821 : Rat) / (95462799072265625 * 2 ^ 481)), ((888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G007082P02AtanValue : QI := ⟨((1638393687589 : Rat) / 1099511627776), ((1638393687591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eea2da0ff6f69706 : q11EdgeS002G007082P02AtanSeries.lo = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07aa4cfb738115aa : q11EdgeS002G007082P02AtanSeries.hi = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanSeries_exact : atser q11EdgeS002G007082P02AtanRatio = q11EdgeS002G007082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P02AtanRatio q11EdgeS002G007082P02AtanDown q11EdgeS002G007082P02AtanUp q11EdgeS002G007082P02AtanH0 q11EdgeS002G007082P02AtanP6 q11EdgeS002G007082P02AtanSeries
    q11EdgeS002G007082P02AtanDown_exact q11EdgeS002G007082P02AtanUp_exact q11EdgeS002G007082P02AtanH0_exact q11EdgeS002G007082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02AtanDown = N3.frac (11113519959) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G007082P02AtanUp = N3.frac (88908159673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P02AtanH0 = N3.frac (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a1263f701c7400fb
  have hBridge7 : q11EdgeS002G007082P02AtanP6 = N3.frac (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8687bcb30419c0c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11113519959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11113519959 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11113519959 : Int) * (923879306585088984433037162400092486729655035110880459768899385733680740296140525469975298542678089447863751468653 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (10267551113440466560287598803322152194715963869889615767704759850814100765815053300479318335591036560390821091859490678345227 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanH0) = N3.frac (10267551113440466560287598803322152194715963869889615767704759850814100765815053300479318335591036560390821091859490678345227) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11113519959 : Int) * (3549928497200535652972271448897196559212992650279198338628550983958920837211497057213006513611082394925932321338498346081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) = N3.frac (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) / (13 : Rat)) = N3.frac (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10267551113440466560287598803322152194715963869889615767704759850814100765815053300479318335591036560390821091859490678345227 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanH0) - ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) / (13 : Rat))) = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10267551113440466560287598803322152194715963869889615767704759850814100765815053300479318335591036560390821091859490678345227 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (39452201206661028604798436420884842499959719150998177658868042047476555560450962449606512803413769359602869179878602964259682930679 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2521331240441647803881643924226701667848109075563257262323735288148598540154550979052675243128772589999131653888518012141865942637888024549913018999 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanH0) + ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) / (13 : Rat))) = N3.frac (2521331240441647803881643924226701667848109075563257262323735288148598540154550979052675243128772589999131653888518012141865942637888024549913018999) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88908159673 : Int) * 137438953472 - (11113519959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G007082P02AtanUp - q11EdgeS002G007082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2521331240441647803881643924226701667848109075563257262323735288148598540154550979052675243128772589999131653888518012141865942637888024549913018999 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanH0) + ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P02AtanUp - q11EdgeS002G007082P02AtanDown)) = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P02AtanSeries.lo = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eea2da0ff6f69706
  have hBridge52 : q11EdgeS002G007082P02AtanSeries.hi = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07aa4cfb738115aa
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanH0) - ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) / (13 : Rat))) = q11EdgeS002G007082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanH0) + ((q11EdgeS002G007082P02AtanDown * q11EdgeS002G007082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P02AtanUp - q11EdgeS002G007082P02AtanDown)) = q11EdgeS002G007082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b4285d8671523a4 : q11EdgeS002G007082P02AtanShifted.lo = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_962c133e8a7de3db : q11EdgeS002G007082P02AtanShifted.hi = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanShifted_exact : atanS q11EdgeS002G007082P02AtanReduced = q11EdgeS002G007082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P02AtanReduced q11EdgeS002G007082P02AtanRatio q11EdgeS002G007082P02AtanIndex q11EdgeS002G007082P02AtanSeries q11EdgeS002G007082P02AtanShifted
    q11EdgeS002G007082P02AtanIndex_exact q11EdgeS002G007082P02AtanRatio_exact q11EdgeS002G007082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02AtanSeries.lo = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eea2da0ff6f69706
  have hBridge5 : q11EdgeS002G007082P02AtanSeries.hi = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_07aa4cfb738115aa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P02AtanSeries.lo) = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P02AtanSeries.hi) = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P02AtanShifted.lo = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b4285d8671523a4
  have hBridge17 : q11EdgeS002G007082P02AtanShifted.hi = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_962c133e8a7de3db
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P02AtanSeries.lo) = q11EdgeS002G007082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P02AtanSeries.hi) = q11EdgeS002G007082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_065b59f914a0428c : q11EdgeS002G007082P02AtanPositive.lo = N3.frac (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84d9cba7f1cd5a7e : q11EdgeS002G007082P02AtanPositive.hi = N3.frac (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P02AtanPositive_exact : atanP q11EdgeS002G007082P02AtanMagnitude = q11EdgeS002G007082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P02AtanMagnitude q11EdgeS002G007082P02AtanReduced q11EdgeS002G007082P02AtanShifted q11EdgeS002G007082P02AtanPositive
    q11EdgeS002G007082P02AtanReduced_exact q11EdgeS002G007082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02AtanMagnitude = N3.frac (2379328374786115969349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (2379328374786115969349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186932313011115969348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P02AtanShifted.lo = N3.frac (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b4285d8671523a4
  have hBridge24 : q11EdgeS002G007082P02AtanShifted.hi = N3.frac (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_962c133e8a7de3db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2521331240470068333687108865532946712054979877863569567091235498240073996770950194966796779115081857255556549557515015428110959985992248621406896759 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P02AtanShifted.hi) = N3.frac (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2521331240441617425686714795234675973052064994234532293339989019551801211762174422104893695887686392984273025286111117932597436113605544594056396169 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P02AtanShifted.lo) = N3.frac (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P02AtanPositive.lo = N3.frac (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_065b59f914a0428c
  have hBridge46 : q11EdgeS002G007082P02AtanPositive.hi = N3.frac (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84d9cba7f1cd5a7e
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P02AtanShifted.hi) = q11EdgeS002G007082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P02AtanShifted.lo) = q11EdgeS002G007082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P02AtanValue_exact : atanI q11EdgeS002G007082P02AtanArgument = q11EdgeS002G007082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P02AtanArgument q11EdgeS002G007082P02AtanMagnitude q11EdgeS002G007082P02AtanPositive q11EdgeS002G007082P02AtanValue
    q11EdgeS002G007082P02AtanMagnitude_exact q11EdgeS002G007082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02AtanArgument = N3.frac (2379328374786115969349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (2379328374786115969349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379328374786115969349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P02AtanPositive.lo = N3.frac (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_065b59f914a0428c
  have hBridge10 : q11EdgeS002G007082P02AtanPositive.hi = N3.frac (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84d9cba7f1cd5a7e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1638393687589 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 373697057146138789124664053281569057963470859332190784568601467597830989495625928920477266486678878585869560226581561703822669906231646681632148599329765873156096 rfl
  have hInt13 : (888138134598285851586763536367657339228532980905467610088969523327309290233645333920290560771377613224207004733070130704207384663358719657537650701747957053702821 : Int) * 1099511627776 < ((1638393687589 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 222324652079765336778080016203706109893574646345535221368977900342117495031692145447127257966780949434414474130971544512292027293583640639763051400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P02AtanPositive.lo) = N3.frac (1638393687589) 1099511627776 := root129_rdn_cert (1638393687589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1638393687591 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 374334137345322914867548764093906316954879872243064019460816430197898460521395532718940498345880267912047851582177802459630815030304403295865027045711621990121471 rfl
  have hInt17 : (888138134598828509594511903395733246939248538480315503753405173499135740411968632921815542055620714984275990571573618685089320961252493795096924836817773236403547 : Int) * 1099511627776 ≤ (1638393687591 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221687571880581211035195305391368850902165633434661986476762937742050024005922541648664026107579560108236182775375303756483882169510884025530172954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G007082P02AtanPositive.hi) = N3.frac (1638393687591) 1099511627776 := root129_rup_cert (1638393687591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P02AtanValue.lo = N3.frac (1638393687589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P02AtanValue.hi = N3.frac (1638393687591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638393687589 : Int) * 1099511627776 = (1638393687589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P02AtanPositive.lo) = q11EdgeS002G007082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638393687591 : Int) * 1099511627776 = (1638393687591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P02AtanPositive.hi) = q11EdgeS002G007082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P02 : EV := ⟨⟨((-246975715983 : Rat) / 549755813888), ((-493951431963 : Rat) / 1099511627776)⟩, ⟨((176588711601 : Rat) / 274877906944), ((706354846405 : Rat) / 1099511627776)⟩, ⟨((1638393687589 : Rat) / 1099511627776), ((1638393687591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P02AtU_exact : edge q11EdgeS002G007082P02U q11EdgeS002G007082Y = q11EdgeS002G007082P02 := by
  refine q11Edge082_exact q11EdgeS002G007082P02U q11EdgeS002G007082Y q11EdgeS002G007082P02LogArgument q11EdgeS002G007082P02AtanArgument q11EdgeS002G007082P02LogValue q11EdgeS002G007082P02AtanValue q11EdgeS002G007082P02
    q11EdgeS002G007082P02LogArgument_exact q11EdgeS002G007082P02AtanArgument_exact q11EdgeS002G007082P02LogValue_exact q11EdgeS002G007082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P02U = N3.frac (2379328374786115969349) (1255646916662387005000) := rfl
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
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (2379328374786115969349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2379328374786115969349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P02LogValue.lo = N3.frac (176588711601) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G007082P02LogValue.hi = N3.frac (706354846405) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176588711601 : Int) * (274877906944 : Int) = (176588711601 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) = N3.frac (176588711601) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (706354846405 : Int) * (1099511627776 : Int) = (706354846405 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) = N3.frac (706354846405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P02AtanValue.lo = N3.frac (1638393687589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P02AtanValue.hi = N3.frac (1638393687591) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176588711601 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98289195343 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) - (1 : Rat)) = N3.frac (-98289195343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2379328374786115969349 : Int) * (-98289195343 : Int) * (345149596312844138225304862720000 : Int) = (-233862271414495268355595661541707 : Int) * 1255646916662387005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) - (1 : Rat))) = N3.frac (-233862271414495268355595661541707) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1638393687589 : Int) * (4314369953910551727816310784 : Int) = (985064041028572796282734375 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.lo) = N3.frac (985064041028572796282734375) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-233862271414495268355595661541707 : Int) * 4314369953910551727816310784 + (985064041028572796282734375 : Int) * 345149596312844138225304862720000) * (345149596312844138225304862720000 : Int) = (-155057148132209444652976911541707 : Int) * 345149596312844138225304862720000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.lo)) = N3.frac (-155057148132209444652976911541707) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((706354846405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-393156781371 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) - (1 : Rat)) = N3.frac (-393156781371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2379328374786115969349 : Int) * (-393156781371 : Int) * (1380598385251376552901219450880000 : Int) = (-935449085655601745047596530197479 : Int) * 1255646916662387005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) - (1 : Rat))) = N3.frac (-935449085655601745047596530197479) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1638393687591 : Int) * (4314369953910551727816310784 : Int) = (985064041029775271668828125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.hi) = N3.frac (985064041029775271668828125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-935449085655601745047596530197479 : Int) * 4314369953910551727816310784 + (985064041029775271668828125 : Int) * 1380598385251376552901219450880000) * (1380598385251376552901219450880000 : Int) = (-620228592526073658113571530197479 : Int) * 1380598385251376552901219450880000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.hi)) = N3.frac (-620228592526073658113571530197479) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345149596312844138225304862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-493951431966 : Int) * 345149596312844138225304862720000 ≤ (-155057148132209444652976911541707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66231248802951424079624423866368 rfl
  have hInt80 : (-155057148132209444652976911541707 : Int) * 1099511627776 < ((-493951431966 : Int)+1) * 345149596312844138225304862720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278918347509892714145680438853631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.lo))) = N3.frac (-493951431966) 1099511627776 := root129_rdn_cert (-493951431966 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380598385251376552901219450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-493951431963 : Int)-1) * 1380598385251376552901219450880000 < (-620228592526073658113571530197479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542910853203603759544485906743295 rfl
  have hInt84 : (-620228592526073658113571530197479 : Int) * 1099511627776 ≤ (-493951431963 : Int) * 1380598385251376552901219450880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 837687532047772793356733544136704 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.hi))) = N3.frac (-493951431963) 1099511627776 := root129_rup_cert (-493951431963 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P02.g.lo = N3.frac (-246975715983) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-493951431966 : Int) * 549755813888 = (-246975715983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.lo))) = q11EdgeS002G007082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P02.g.hi = N3.frac (-493951431963) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-493951431963 : Int) * 1099511627776 = (-493951431963 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P02AtanValue.hi))) = q11EdgeS002G007082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P02.l.lo = N3.frac (176588711601) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176588711601 : Int) * 274877906944 = (176588711601 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.lo) = q11EdgeS002G007082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P02.l.hi = N3.frac (706354846405) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (706354846405 : Int) * 1099511627776 = (706354846405 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P02LogValue.hi) = q11EdgeS002G007082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P02.a.lo = N3.frac (1638393687589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1638393687589 : Int) * 1099511627776 = (1638393687589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P02AtanValue.lo = q11EdgeS002G007082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P02.a.hi = N3.frac (1638393687591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1638393687591 : Int) * 1099511627776 = (1638393687591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P02AtanValue.hi = q11EdgeS002G007082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P02_exact : edge (q11EdgeS002G007082X - pinnedEdge 2) q11EdgeS002G007082Y = q11EdgeS002G007082P02 := by
  rw [q11EdgeS002G007082P02U_exact]
  exact q11EdgeS002G007082P02AtU_exact

end Li2Lean.P0.Q11Data
end
