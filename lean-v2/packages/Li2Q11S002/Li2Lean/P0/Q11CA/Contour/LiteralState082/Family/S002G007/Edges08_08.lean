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
def q11EdgeS002G007082P08U : Rat := ((1437593187289325715599 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082P08LogArgument : Rat := ((2103690416727211940372378417732873431928801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082P08AtanArgument : Rat := ((1437593187289325715599 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082P08U_exact : q11EdgeS002G007082X - pinnedEdge 8 = q11EdgeS002G007082P08U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (40 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (1437593187289325715599 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 8) = N3.frac (1437593187289325715599) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P08U = N3.frac (1437593187289325715599) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1437593187289325715599 : Int) * 1255646916662387005000 = (1437593187289325715599 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 8) = q11EdgeS002G007082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P08LogArgument_exact : q11EdgeS002G007082P08U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P08LogArgument := by
  have hBridge1 : q11EdgeS002G007082P08U = N3.frac (1437593187289325715599) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1437593187289325715599 : Int) * (1437593187289325715599 : Int) * (1576649179323759456492209704392870025000000 : Int) = (2066674172140682324221753417732873431928801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082P08U * q11EdgeS002G007082P08U) = N3.frac (2066674172140682324221753417732873431928801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08U ^ 2) = (q11EdgeS002G007082P08U * q11EdgeS002G007082P08U) := pow_two q11EdgeS002G007082P08U
  have hBridge8 : (q11EdgeS002G007082P08U ^ 2) = N3.frac (2066674172140682324221753417732873431928801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2066674172140682324221753417732873431928801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (2103690416727211940372378417732873431928801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P08U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P08LogArgument = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2103690416727211940372378417732873431928801 : Int) * 1576649179323759456492209704392870025000000 = (2103690416727211940372378417732873431928801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P08U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P08AtanArgument_exact : q11EdgeS002G007082P08U / q11EdgeS002G007082Y = q11EdgeS002G007082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P08U = N3.frac (1437593187289325715599) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1437593187289325715599 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (1437593187289325715599 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P08U / q11EdgeS002G007082Y) = N3.frac (1437593187289325715599) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P08AtanArgument = N3.frac (1437593187289325715599) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1437593187289325715599 : Int) * 192396061775000000000 = (1437593187289325715599 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P08U / q11EdgeS002G007082Y) = q11EdgeS002G007082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P08LogK : Int := 1
def q11EdgeS002G007082P08LogDown : Rat := ((366763910571 : Rat) / 549755813888)
def q11EdgeS002G007082P08LogUp : Rat := ((733527821143 : Rat) / 1099511627776)
def q11EdgeS002G007082P08LogY : Rat := ((-182991903317 : Rat) / 916519724459)
theorem q11EdgeS002G007082P08LogK_exact : logRed q11EdgeS002G007082P08LogArgument = q11EdgeS002G007082P08LogK := by
  have hBridge1 : q11EdgeS002G007082P08LogArgument = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (622577451814688016739602848431348515511201 : Int) * 2103690416727211940372378417732873431928801 + (-830692227686792384054653075733188853331838 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P08LogArgument.num = (2103690416727211940372378417732873431928801 : Int) ∧ q11EdgeS002G007082P08LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (622577451814688016739602848431348515511201) (-830692227686792384054653075733188853331838) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2103690416727211940372378417732873431928801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2103690416727211940372378417732873431928801 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2103690416727211940372378417732873431928801 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2103690416727211940372378417732873431928801 : Int) * 1 * (1576649179323759456492209704392870025000000 : Int) = (2103690416727211940372378417732873431928801 : Int) * 1576649179323759456492209704392870025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P08LogArgument / pow2z (0 : Int)) = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt41 : (4 : Int) * 1576649179323759456492209704392870025000000 < (2103690416727211940372378417732873431928801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474532886597995148296435627140195786402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2103690416727211940372378417732873431928801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G007082P08LogDown_exact : rdn (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK) = q11EdgeS002G007082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogArgument = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3153298358647518912984419408785740050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2103690416727211940372378417732873431928801 : Int) * 1 * (3153298358647518912984419408785740050000000 : Int) = (2103690416727211940372378417732873431928801 : Int) * 1576649179323759456492209704392870025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK) = N3.frac (2103690416727211940372378417732873431928801) (3153298358647518912984419408785740050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3153298358647518912984419408785740050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733527821142 : Int) * 3153298358647518912984419408785740050000000 ≤ (2103690416727211940372378417732873431928801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3149156887279784149623259889313381745976576 rfl
  have hInt18 : (2103690416727211940372378417732873431928801 : Int) * 1099511627776 < ((733527821142 : Int)+1) * 3153298358647518912984419408785740050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4141471367734763361159519472358304023423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK)) = N3.frac (733527821142) 1099511627776 := root129_rdn_cert (733527821142 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P08LogDown = N3.frac (366763910571) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733527821142 : Int) * 549755813888 = (366763910571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK)) = q11EdgeS002G007082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P08LogUp_exact : rup (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK) = q11EdgeS002G007082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogArgument = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3153298358647518912984419408785740050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2103690416727211940372378417732873431928801 : Int) * 1 * (3153298358647518912984419408785740050000000 : Int) = (2103690416727211940372378417732873431928801 : Int) * 1576649179323759456492209704392870025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK) = N3.frac (2103690416727211940372378417732873431928801) (3153298358647518912984419408785740050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3153298358647518912984419408785740050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733527821143 : Int)-1) * 3153298358647518912984419408785740050000000 < (2103690416727211940372378417732873431928801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3149156887279784149623259889313381745976575 rfl
  have hInt18 : (2103690416727211940372378417732873431928801 : Int) * 1099511627776 ≤ (733527821143 : Int) * 3153298358647518912984419408785740050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4141471367734763361159519472358304023424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK)) = N3.frac (733527821143) 1099511627776 := root129_rup_cert (733527821143 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P08LogUp = N3.frac (733527821143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733527821143 : Int) * 1099511627776 = (733527821143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P08LogArgument / pow2z q11EdgeS002G007082P08LogK)) = q11EdgeS002G007082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P08LogY_exact : logCoordinate q11EdgeS002G007082P08LogDown = q11EdgeS002G007082P08LogY := by
  have hBridge1 : q11EdgeS002G007082P08LogDown = N3.frac (366763910571) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366763910571 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182991903317 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P08LogDown - (1 : Rat)) = N3.frac (-182991903317) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366763910571 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916519724459 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P08LogDown + (1 : Rat)) = N3.frac (916519724459) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182991903317 : Int) * 549755813888 * (916519724459 : Int) = (-182991903317 : Int) * 549755813888 * (916519724459 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P08LogDown - (1 : Rat)) / (q11EdgeS002G007082P08LogDown + (1 : Rat))) = N3.frac (-182991903317) (916519724459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P08LogDown = ((q11EdgeS002G007082P08LogDown - (1 : Rat)) / (q11EdgeS002G007082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P08LogDown = N3.frac (-182991903317) (916519724459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt23 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182991903317 : Int) * 916519724459 = (-182991903317 : Int) * 916519724459 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P08LogDown = q11EdgeS002G007082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P08LogH0 : Rat := ((1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708 : Rat) / 1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465)
def q11EdgeS002G007082P08LogH1 : Rat := ((589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387 : Rat) / 1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265)
def q11EdgeS002G007082P08LogH2 : Rat := ((422826635842507972433507956293644735313668413758305567701464107536593659488 : Rat) / 2053781011235979436672471291630938525022582062882221976734749337248181590065)
def q11EdgeS002G007082P08LogH3 : Rat := ((72092339328251017079489886771832410987028425742655 : Rat) / 488990585861512534692731398083827961141927320558373)
def q11EdgeS002G007082P08LogH4 : Rat := ((9541466788662618591691892 : Rat) / 83160832126917727001425419)
def q11EdgeS002G007082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P08LogP1 : Rat := ((33486036679578275602489 : Rat) / 840008405322401282842681)
def q11EdgeS002G007082P08LogP2 : Rat := ((1121314652506061665112369358060496015942995121 : Rat) / 705614121012283599845211252646216394144195267761)
def q11EdgeS002G007082P08LogP3 : Rat := ((37548383583166549094046301463726895833219238897053662812075462456169 : Rat) / 592721792564496229919905134669823528145045328393137655623304282034107241)
def q11EdgeS002G007082P08LogP4 : Rat := ((1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641 : Rat) / 497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121)
def q11EdgeS002G007082P08LogP5 : Rat := ((42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449 : Rat) / 418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401)
def q11EdgeS002G007082P08LogP6 : Rat := ((1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561 : Rat) / 351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081)
theorem q11EdgeS002G007082P08LogH6_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 6 0 = q11EdgeS002G007082P08LogH6 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P08LogH5_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 5 1 = q11EdgeS002G007082P08LogH5 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33486036679578275602489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840008405322401282842681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH6)) = q11EdgeS002G007082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 5 0 q11EdgeS002G007082P08LogH6 q11EdgeS002G007082P08LogH5 q11EdgeS002G007082P08LogH6_exact hBridge32
theorem q11EdgeS002G007082P08LogH4_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 4 2 = q11EdgeS002G007082P08LogH4 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH4 = N3.frac (9541466788662618591691892) (83160832126917727001425419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9240092458546414111269491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33486036679578275602489 : Int) * (1 : Int) * (9240092458546414111269491 : Int) = (33486036679578275602489 : Int) * 840008405322401282842681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH5) = N3.frac (33486036679578275602489) (9240092458546414111269491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9240092458546414111269491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83160832126917727001425419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9240092458546414111269491 + (33486036679578275602489 : Int) * 9) * (83160832126917727001425419 : Int) = (9541466788662618591691892 : Int) * 9 * 9240092458546414111269491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH5)) = N3.frac (9541466788662618591691892) (83160832126917727001425419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83160832126917727001425419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83160832126917727001425419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9541466788662618591691892 : Int) * 83160832126917727001425419 = (9541466788662618591691892 : Int) * 83160832126917727001425419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH5)) = q11EdgeS002G007082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 4 1 q11EdgeS002G007082P08LogH5 q11EdgeS002G007082P08LogH4 q11EdgeS002G007082P08LogH5_exact hBridge32
theorem q11EdgeS002G007082P08LogH3_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 3 3 = q11EdgeS002G007082P08LogH3 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH3 = N3.frac (72092339328251017079489886771832410987028425742655) (488990585861512534692731398083827961141927320558373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P08LogH4 = N3.frac (9541466788662618591691892) (83160832126917727001425419) := rfl
  have hInt19 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83160832126917727001425419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69855797980216076384675914011975423020275331508339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33486036679578275602489 : Int) * (9541466788662618591691892 : Int) * (69855797980216076384675914011975423020275331508339 : Int) = (319505906862134384973424679979569709536156319188 : Int) * 840008405322401282842681 * 83160832126917727001425419 := rfl
  have hBridge23 : ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH4) = N3.frac (319505906862134384973424679979569709536156319188) (69855797980216076384675914011975423020275331508339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69855797980216076384675914011975423020275331508339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488990585861512534692731398083827961141927320558373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69855797980216076384675914011975423020275331508339 + (319505906862134384973424679979569709536156319188 : Int) * 7) * (488990585861512534692731398083827961141927320558373 : Int) = (72092339328251017079489886771832410987028425742655 : Int) * 7 * 69855797980216076384675914011975423020275331508339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH4)) = N3.frac (72092339328251017079489886771832410987028425742655) (488990585861512534692731398083827961141927320558373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488990585861512534692731398083827961141927320558373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488990585861512534692731398083827961141927320558373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72092339328251017079489886771832410987028425742655 : Int) * 488990585861512534692731398083827961141927320558373 = (72092339328251017079489886771832410987028425742655 : Int) * 488990585861512534692731398083827961141927320558373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH4)) = q11EdgeS002G007082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 3 2 q11EdgeS002G007082P08LogH4 q11EdgeS002G007082P08LogH3 q11EdgeS002G007082P08LogH4_exact hBridge32
theorem q11EdgeS002G007082P08LogH2_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 2 4 = q11EdgeS002G007082P08LogH2 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH2 = N3.frac (422826635842507972433507956293644735313668413758305567701464107536593659488) (2053781011235979436672471291630938525022582062882221976734749337248181590065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P08LogH3 = N3.frac (72092339328251017079489886771832410987028425742655) (488990585861512534692731398083827961141927320558373) := rfl
  have hInt19 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488990585861512534692731398083827961141927320558373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (410756202247195887334494258326187705004516412576444395346949867449636318013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33486036679578275602489 : Int) * (72092339328251017079489886771832410987028425742655 : Int) * (410756202247195887334494258326187705004516412576444395346949867449636318013 : Int) = (2414086719062417019802739593491406061830400236372234470902848017391468295 : Int) * 840008405322401282842681 * 488990585861512534692731398083827961141927320558373 := rfl
  have hBridge23 : ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH3) = N3.frac (2414086719062417019802739593491406061830400236372234470902848017391468295) (410756202247195887334494258326187705004516412576444395346949867449636318013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (410756202247195887334494258326187705004516412576444395346949867449636318013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2053781011235979436672471291630938525022582062882221976734749337248181590065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 410756202247195887334494258326187705004516412576444395346949867449636318013 + (2414086719062417019802739593491406061830400236372234470902848017391468295 : Int) * 5) * (2053781011235979436672471291630938525022582062882221976734749337248181590065 : Int) = (422826635842507972433507956293644735313668413758305567701464107536593659488 : Int) * 5 * 410756202247195887334494258326187705004516412576444395346949867449636318013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH3)) = N3.frac (422826635842507972433507956293644735313668413758305567701464107536593659488) (2053781011235979436672471291630938525022582062882221976734749337248181590065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2053781011235979436672471291630938525022582062882221976734749337248181590065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2053781011235979436672471291630938525022582062882221976734749337248181590065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422826635842507972433507956293644735313668413758305567701464107536593659488 : Int) * 2053781011235979436672471291630938525022582062882221976734749337248181590065 = (422826635842507972433507956293644735313668413758305567701464107536593659488 : Int) * 2053781011235979436672471291630938525022582062882221976734749337248181590065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH3)) = q11EdgeS002G007082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 2 3 q11EdgeS002G007082P08LogH3 q11EdgeS002G007082P08LogH2 q11EdgeS002G007082P08LogH3_exact hBridge32
theorem q11EdgeS002G007082P08LogH1_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 1 5 = q11EdgeS002G007082P08LogH1 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH1 = N3.frac (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387) (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P08LogH2 = N3.frac (422826635842507972433507956293644735313668413758305567701464107536593659488) (2053781011235979436672471291630938525022582062882221976734749337248181590065) := rfl
  have hInt19 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2053781011235979436672471291630938525022582062882221976734749337248181590065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33486036679578275602489 : Int) * (422826635842507972433507956293644735313668413758305567701464107536593659488 : Int) * (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) = (14158788236924908359848591612963089118226229561869603017303997915962702952007136744407200511265632 : Int) * 840008405322401282842681 * 2053781011235979436672471291630938525022582062882221976734749337248181590065 := rfl
  have hBridge23 : ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH2) = N3.frac (14158788236924908359848591612963089118226229561869603017303997915962702952007136744407200511265632) (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 + (14158788236924908359848591612963089118226229561869603017303997915962702952007136744407200511265632 : Int) * 3) * (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) = (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387 : Int) * 3 * 1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH2)) = N3.frac (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387) (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387 : Int) * 1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 = (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387 : Int) * 1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH2)) = q11EdgeS002G007082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 1 4 q11EdgeS002G007082P08LogH2 q11EdgeS002G007082P08LogH1 q11EdgeS002G007082P08LogH2_exact hBridge32
theorem q11EdgeS002G007082P08LogH0_exact : hsum (q11EdgeS002G007082P08LogY ^ 2) 0 6 = q11EdgeS002G007082P08LogH0 := by
  have hBridge1 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt2 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge6 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge8 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P08LogH0 = N3.frac (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708) (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P08LogH1 = N3.frac (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387) (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265) := rfl
  have hInt19 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33486036679578275602489 : Int) * (589223225613512840997335101056090910872185222714078079270934449414683757777055103208536991787120387 : Int) * (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) = (19730750545353516687466424250005903893031152920353172202273366700777357914709320434077129372059903844804615459622799843243 : Int) * 840008405322401282842681 * 1725193312129763797912459528329383465261876979456625428760891354496163164475143899392389373827564265 := rfl
  have hBridge23 : ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH1) = N3.frac (19730750545353516687466424250005903893031152920353172202273366700777357914709320434077129372059903844804615459622799843243) (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 + (19730750545353516687466424250005903893031152920353172202273366700777357914709320434077129372059903844804615459622799843243 : Int) * 1) * (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) = (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708 : Int) * 1 * 1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH1)) = N3.frac (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708) (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708 : Int) * 1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 = (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708 : Int) * 1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P08LogY ^ 2) * q11EdgeS002G007082P08LogH1)) = q11EdgeS002G007082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 0 5 q11EdgeS002G007082P08LogH1 q11EdgeS002G007082P08LogH0 q11EdgeS002G007082P08LogH1_exact hBridge32
theorem q11EdgeS002G007082P08LogP0_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P08LogP0 := by
  have hBridge1 : q11EdgeS002G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P08LogP1_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P08LogP1 := by
  have hBridge1 : q11EdgeS002G007082P08LogP1 = N3.frac (33486036679578275602489) (840008405322401282842681) := rfl
  have hBridge2 : q11EdgeS002G007082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt4 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge8 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge10 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33486036679578275602489 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 1 * 840008405322401282842681 := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogP0 * (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33486036679578275602489 : Int) * 840008405322401282842681 = (33486036679578275602489 : Int) * 840008405322401282842681 := rfl
  have hBridge19 : (q11EdgeS002G007082P08LogP0 * (q11EdgeS002G007082P08LogY ^ 2)) = q11EdgeS002G007082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 0 q11EdgeS002G007082P08LogP0 q11EdgeS002G007082P08LogP1 q11EdgeS002G007082P08LogP0_exact hBridge19
theorem q11EdgeS002G007082P08LogP2_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P08LogP2 := by
  have hBridge1 : q11EdgeS002G007082P08LogP2 = N3.frac (1121314652506061665112369358060496015942995121) (705614121012283599845211252646216394144195267761) := rfl
  have hBridge2 : q11EdgeS002G007082P08LogP1 = N3.frac (33486036679578275602489) (840008405322401282842681) := rfl
  have hBridge3 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt4 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge8 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge10 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge9.trans hBridge8
  have hInt11 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705614121012283599845211252646216394144195267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33486036679578275602489 : Int) * (33486036679578275602489 : Int) * (705614121012283599845211252646216394144195267761 : Int) = (1121314652506061665112369358060496015942995121 : Int) * 840008405322401282842681 * 840008405322401282842681 := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogP1 * (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (1121314652506061665112369358060496015942995121) (705614121012283599845211252646216394144195267761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705614121012283599845211252646216394144195267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705614121012283599845211252646216394144195267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1121314652506061665112369358060496015942995121 : Int) * 705614121012283599845211252646216394144195267761 = (1121314652506061665112369358060496015942995121 : Int) * 705614121012283599845211252646216394144195267761 := rfl
  have hBridge19 : (q11EdgeS002G007082P08LogP1 * (q11EdgeS002G007082P08LogY ^ 2)) = q11EdgeS002G007082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 1 q11EdgeS002G007082P08LogP1 q11EdgeS002G007082P08LogP2 q11EdgeS002G007082P08LogP1_exact hBridge19
theorem q11EdgeS002G007082P08LogP3_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P08LogP3 := by
  have hBridge1 : q11EdgeS002G007082P08LogP3 = N3.frac (37548383583166549094046301463726895833219238897053662812075462456169) (592721792564496229919905134669823528145045328393137655623304282034107241) := rfl
  have hBridge2 : q11EdgeS002G007082P08LogP2 = N3.frac (1121314652506061665112369358060496015942995121) (705614121012283599845211252646216394144195267761) := rfl
  have hBridge3 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt4 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge8 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge10 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge9.trans hBridge8
  have hInt11 : (705614121012283599845211252646216394144195267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592721792564496229919905134669823528145045328393137655623304282034107241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1121314652506061665112369358060496015942995121 : Int) * (33486036679578275602489 : Int) * (592721792564496229919905134669823528145045328393137655623304282034107241 : Int) = (37548383583166549094046301463726895833219238897053662812075462456169 : Int) * 705614121012283599845211252646216394144195267761 * 840008405322401282842681 := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogP2 * (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (37548383583166549094046301463726895833219238897053662812075462456169) (592721792564496229919905134669823528145045328393137655623304282034107241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592721792564496229919905134669823528145045328393137655623304282034107241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592721792564496229919905134669823528145045328393137655623304282034107241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37548383583166549094046301463726895833219238897053662812075462456169 : Int) * 592721792564496229919905134669823528145045328393137655623304282034107241 = (37548383583166549094046301463726895833219238897053662812075462456169 : Int) * 592721792564496229919905134669823528145045328393137655623304282034107241 := rfl
  have hBridge19 : (q11EdgeS002G007082P08LogP2 * (q11EdgeS002G007082P08LogY ^ 2)) = q11EdgeS002G007082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 2 q11EdgeS002G007082P08LogP2 q11EdgeS002G007082P08LogP3 q11EdgeS002G007082P08LogP2_exact hBridge19
theorem q11EdgeS002G007082P08LogP4_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P08LogP4 := by
  have hBridge1 : q11EdgeS002G007082P08LogP4 = N3.frac (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641) (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121) := rfl
  have hBridge2 : q11EdgeS002G007082P08LogP3 = N3.frac (37548383583166549094046301463726895833219238897053662812075462456169) (592721792564496229919905134669823528145045328393137655623304282034107241) := rfl
  have hBridge3 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt4 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge8 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge10 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge9.trans hBridge8
  have hInt11 : (592721792564496229919905134669823528145045328393137655623304282034107241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37548383583166549094046301463726895833219238897053662812075462456169 : Int) * (33486036679578275602489 : Int) * (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 : Int) = (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641 : Int) * 592721792564496229919905134669823528145045328393137655623304282034107241 * 840008405322401282842681 := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogP3 * (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641) (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641 : Int) * 497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 = (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641 : Int) * 497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 := rfl
  have hBridge19 : (q11EdgeS002G007082P08LogP3 * (q11EdgeS002G007082P08LogY ^ 2)) = q11EdgeS002G007082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 3 q11EdgeS002G007082P08LogP3 q11EdgeS002G007082P08LogP4 q11EdgeS002G007082P08LogP3_exact hBridge19
theorem q11EdgeS002G007082P08LogP5_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P08LogP5 := by
  have hBridge1 : q11EdgeS002G007082P08LogP5 = N3.frac (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449) (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401) := rfl
  have hBridge2 : q11EdgeS002G007082P08LogP4 = N3.frac (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641) (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121) := rfl
  have hBridge3 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt4 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge8 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge10 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge9.trans hBridge8
  have hInt11 : (497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1257346549924789824068132384154440844011790493622511056990076950632779755859125428229804641 : Int) * (33486036679578275602489 : Int) * (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 : Int) = (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449 : Int) * 497891287771937604015139835015695083769661465932648031388424633332226021493548022912666485953121 * 840008405322401282842681 := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogP4 * (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449) (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449 : Int) * 418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 = (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449 : Int) * 418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 := rfl
  have hBridge19 : (q11EdgeS002G007082P08LogP4 * (q11EdgeS002G007082P08LogY ^ 2)) = q11EdgeS002G007082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 4 q11EdgeS002G007082P08LogP4 q11EdgeS002G007082P08LogP5 q11EdgeS002G007082P08LogP4_exact hBridge19
theorem q11EdgeS002G007082P08LogP6_exact : (q11EdgeS002G007082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P08LogP6 := by
  have hBridge1 : q11EdgeS002G007082P08LogP6 = N3.frac (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561) (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081) := rfl
  have hBridge2 : q11EdgeS002G007082P08LogP5 = N3.frac (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449) (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401) := rfl
  have hBridge3 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hInt4 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge8 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge10 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge9.trans hBridge8
  have hInt11 : (418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42103552689722709573806661363973020070746455253802748649971976401535736127948981869677098334348637646521043351449 : Int) * (33486036679578275602489 : Int) * (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 : Int) = (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561 : Int) * 418232866665222100402146344092930759591105351827342708481767656456107132899409652202085422496249666587794909350583957401 * 840008405322401282842681 := rfl
  have hBridge15 : (q11EdgeS002G007082P08LogP5 * (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561) (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561 : Int) * 351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 = (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561 : Int) * 351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 := rfl
  have hBridge19 : (q11EdgeS002G007082P08LogP5 * (q11EdgeS002G007082P08LogY ^ 2)) = q11EdgeS002G007082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08LogY ^ 2) 5 q11EdgeS002G007082P08LogP5 q11EdgeS002G007082P08LogP6 q11EdgeS002G007082P08LogP5_exact hBridge19
def q11EdgeS002G007082P08LogPositive : QI := ⟨((158544804697 : Rat) / 549755813888), ((317089613067 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P08LogPositive_exact : logPos q11EdgeS002G007082P08LogArgument q11EdgeS002G007082P08LogK = q11EdgeS002G007082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P08LogArgument q11EdgeS002G007082P08LogK q11EdgeS002G007082P08LogDown q11EdgeS002G007082P08LogUp q11EdgeS002G007082P08LogY q11EdgeS002G007082P08LogH0 q11EdgeS002G007082P08LogP6 q11EdgeS002G007082P08LogPositive
    q11EdgeS002G007082P08LogDown_exact q11EdgeS002G007082P08LogUp_exact q11EdgeS002G007082P08LogY_exact q11EdgeS002G007082P08LogH0_exact q11EdgeS002G007082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P08LogDown = N3.frac (366763910571) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082P08LogUp = N3.frac (733527821143) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P08LogY = N3.frac (-182991903317) (916519724459) := rfl
  have hBridge7 : q11EdgeS002G007082P08LogH0 = N3.frac (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708) (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465) := rfl
  have hBridge8 : q11EdgeS002G007082P08LogP6 = N3.frac (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561) (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (366763910571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366763910570 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916519724459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916519724458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182991903317 : Int) * 1 < (0 : Int) * 916519724459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182991903316 rfl
  have hBridge16 : q11EdgeS002G007082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082P08LogY) = N3.frac (182991903317) (916519724459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182991903317) (916519724459))
  have hInt18 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182991903317 : Int) * (1468907633540348094580903506532010985876211197002095657091598296321188573411163765314303118321564998571513976359396212237708 : Int) * (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) = (-268798203658418644942073866101812032293041491892080328728891340853408856204180836630848634345131433534729728672272855314298674557677436 : Int) * 916519724459 * 1449176882994994577893437082282005081983180044081742484889324929620411215496454444880225988949505094726709360899773412394465 := rfl
  have hBridge22 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0) = N3.frac (-268798203658418644942073866101812032293041491892080328728891340853408856204180836630848634345131433534729728672272855314298674557677436) (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-268798203658418644942073866101812032293041491892080328728891340853408856204180836630848634345131433534729728672272855314298674557677436 : Int) * (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) = (-537596407316837289884147732203624064586082983784160657457782681706817712408361673261697268690262867069459457344545710628597349115354872 : Int) * 1 * 1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) = N3.frac (-537596407316837289884147732203624064586082983784160657457782681706817712408361673261697268690262867069459457344545710628597349115354872) (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321990906158212120369649629613465662882199586219631848274615094750697191566974748700751322453717436288523842447568582059594863886568295681440607216547769179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182991903317 : Int) * (1409881109708611216426331076445671334768872072238222891339833197987874867936329211922967134192829947524264651210388605156747058246156561 : Int) * (321990906158212120369649629613465662882199586219631848274615094750697191566974748700751322453717436288523842447568582059594863886568295681440607216547769179 : Int) = (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * 916519724459 * 351319123380869698269396369376784660815717946191431130589338201531373652209665094274081377196759689325803472885243425492573612726175227888632081 := rfl
  have hBridge32 : ((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) = N3.frac (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837) (321990906158212120369649629613465662882199586219631848274615094750697191566974748700751322453717436288523842447568582059594863886568295681440607216547769179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916519724459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182991903317 : Int) * (-182991903317 : Int) * (840008405322401282842681 : Int) = (33486036679578275602489 : Int) * 916519724459 * 916519724459 := rfl
  have hBridge37 : (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) = N3.frac (33486036679578275602489) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082P08LogY ^ 2) = (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogY) := pow_two q11EdgeS002G007082P08LogY
  have hBridge39 : (q11EdgeS002G007082P08LogY ^ 2) = N3.frac (33486036679578275602489) (840008405322401282842681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840008405322401282842681 - (33486036679578275602489 : Int) * 1) * (840008405322401282842681 : Int) = (806522368642823007240192 : Int) * 1 * 840008405322401282842681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2)) = N3.frac (806522368642823007240192) (840008405322401282842681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (321990906158212120369649629613465662882199586219631848274615094750697191566974748700751322453717436288523842447568582059594863886568295681440607216547769179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840008405322401282842681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (309155083057172730542474923366935618557551615850306533459642669866239572353412328600221052274569177677802530521821975219012616018803763774159570039711203328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (806522368642823007240192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * 840008405322401282842681 * (309155083057172730542474923366935618557551615850306533459642669866239572353412328600221052274569177677802530521821975219012616018803763774159570039711203328 : Int) = (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * 321990906158212120369649629613465662882199586219631848274615094750697191566974748700751322453717436288523842447568582059594863886568295681440607216547769179 * (806522368642823007240192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))) = N3.frac (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837) (309155083057172730542474923366935618557551615850306533459642669866239572353412328600221052274569177677802530521821975219012616018803763774159570039711203328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (309155083057172730542474923366935618557551615850306533459642669866239572353412328600221052274569177677802530521821975219012616018803763774159570039711203328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * (154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 : Int) = (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * 1 * 309155083057172730542474923366935618557551615850306533459642669866239572353412328600221052274569177677802530521821975219012616018803763774159570039711203328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2)))) = N3.frac (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837) (154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G007082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G007082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G007082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733527821143 : Int) * 549755813888 - (366763910571 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G007082P08LogUp - q11EdgeS002G007082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733527821142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (366763910571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (733527821142 : Int) = (1 : Int) * 1099511627776 * (366763910571 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082P08LogUp - q11EdgeS002G007082P08LogDown) / q11EdgeS002G007082P08LogDown) = N3.frac (1) (733527821142) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-537596407316837289884147732203624064586082983784160657457782681706817712408361673261697268690262867069459457344545710628597349115354872 : Int) * 154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 - (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * 1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435) * (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 : Int) = (-24087973866164749589705519770294421799291300779887299257123986920431926898781475617948219661114139956633694176179944319080782043355629390076653484530050354213 : Int) * 1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 * 154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) = N3.frac (-24087973866164749589705519770294421799291300779887299257123986920431926898781475617948219661114139956633694176179944319080782043355629390076653484530050354213) (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24087973866164749589705519770294421799291300779887299257123986920431926898781475617948219661114139956633694176179944319080782043355629390076653484530050354213 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640) * (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 : Int) = (1636776558197005945312486845420961224675917978187474034894297985763238143610206499376979434155767193667820811080212608293503222219209770136122877180535374771195473168137963 : Int) * 59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogK : Rat) * L2.lo)) = N3.frac (1636776558197005945312486845420961224675917978187474034894297985763238143610206499376979434155767193667820811080212608293503222219209770136122877180535374771195473168137963) (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19837451162835250209808807582711702190776228683728002563660404649750372559343957751847517520951522234325662375150243409886642861206574842175239077548135546880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-537596407316837289884147732203624064586082983784160657457782681706817712408361673261697268690262867069459457344545710628597349115354872 : Int) * 154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 + (257996827716262853758628938593978824895183778784158323123954953157104116771698898460090405471982902591982420565812158660841945312804848997357212837 : Int) * 1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435) * (19837451162835250209808807582711702190776228683728002563660404649750372559343957751847517520951522234325662375150243409886642861206574842175239077548135546880 : Int) = (-8029324555835730749394374125383379693975868536865263197774026038328870989270435234580022615614842581068953060117826827801806624835777166405639918854998823241 : Int) * 1328199197494924913207091967317556208673261879274386095923358055606218854689083698713070526649651188283340357359636316243309237216719435 * 154577541528586365271237461683467809278775807925153266729821334933119786176706164300110526137284588838901265260910987609506308009401881887079785019855601664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) = N3.frac (-8029324555835730749394374125383379693975868536865263197774026038328870989270435234580022615614842581068953060117826827801806624835777166405639918854998823241) (19837451162835250209808807582711702190776228683728002563660404649750372559343957751847517520951522234325662375150243409886642861206574842175239077548135546880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19837451162835250209808807582711702190776228683728002563660404649750372559343957751847517520951522234325662375150243409886642861206574842175239077548135546880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733527821142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8029324555835730749394374125383379693975868536865263197774026038328870989270435234580022615614842581068953060117826827801806624835777166405639918854998823241 : Int) * 733527821142 + (1 : Int) * 19837451162835250209808807582711702190776228683728002563660404649750372559343957751847517520951522234325662375150243409886642861206574842175239077548135546880) * (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 : Int) = (-24087973667426060555869321165437959903618013365079083298977160945315957795952434813996306911958421358144434315592812249215246137423328985401303528472799523803 : Int) * 19837451162835250209808807582711702190776228683728002563660404649750372559343957751847517520951522234325662375150243409886642861206574842175239077548135546880 * 733527821142 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogUp - q11EdgeS002G007082P08LogDown) / q11EdgeS002G007082P08LogDown)) = N3.frac (-24087973667426060555869321165437959903618013365079083298977160945315957795952434813996306911958421358144434315592812249215246137423328985401303528472799523803) (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24087973667426060555869321165437959903618013365079083298977160945315957795952434813996306911958421358144434315592812249215246137423328985401303528472799523803 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640) * (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 : Int) = (1636776577150204286099965383776308633571669343616050605855215903126133452154367534714538549263661182443532100786441497431583141372208802624469919706863514547093998142259477 : Int) * 59512353488505750629426422748135106572328686051184007690981213949251117678031873255542552562854566702976987125450730229659928583619724526525717232644406640640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogUp - q11EdgeS002G007082P08LogDown) / q11EdgeS002G007082P08LogDown)) + ((q11EdgeS002G007082P08LogK : Rat) * L2.hi)) = N3.frac (1636776577150204286099965383776308633571669343616050605855215903126133452154367534714538549263661182443532100786441497431583141372208802624469919706863514547093998142259477) (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317089609394 : Int) * 5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 ≤ (1636776558197005945312486845420961224675917978187474034894297985763238143610206499376979434155767193667820811080212608293503222219209770136122877180535374771195473168137963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2779344478030920813528487173752314858684381831276507519195763025335208799151816669726484185574106113823032604131180159007153560470965848026702356237322260581903437070860288 rfl
  have hInt115 : (1636776558197005945312486845420961224675917978187474034894297985763238143610206499376979434155767193667820811080212608293503222219209770136122877180535374771195473168137963 : Int) * 1099511627776 < ((317089609394 : Int)+1) * 5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2896195825056862106300540264233592369053873292928510304117112145301074853919765481261384367859747674836729504237763077311427885568207709877132676477941739418096562929139711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogK : Rat) * L2.lo))) = N3.frac (317089609394) 1099511627776 := root129_rdn_cert (317089609394 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317089613067 : Int)-1) * 5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 < (1636776577150204286099965383776308633571669343616050605855215903126133452154367534714538549263661182443532100786441497431583141372208802624469919706863514547093998142259477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457310780314940587093014358452421096760403154346292113119010450565895464575238525179829442490787672292609416018113932268529108041225704863010527100153307875637570832433151 rfl
  have hInt119 : (1636776577150204286099965383776308633571669343616050605855215903126133452154367534714538549263661182443532100786441497431583141372208802624469919706863514547093998142259477 : Int) * 1099511627776 ≤ (317089613067 : Int) * 5675540303087782919829027437985907227738255124205017823312875170636283653071582150987868553433853788659762108368943236318581446039173557903835032715264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4218229522772842332736013079533486130977851969858725710193864720070388188496343625808039110943066116367152692350829304050052337997947853040824505615110692124362429167566848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogUp - q11EdgeS002G007082P08LogDown) / q11EdgeS002G007082P08LogDown)) + ((q11EdgeS002G007082P08LogK : Rat) * L2.hi))) = N3.frac (317089613067) 1099511627776 := root129_rup_cert (317089613067 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082P08LogPositive.lo = N3.frac (158544804697) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G007082P08LogPositive.hi = N3.frac (317089613067) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317089609394 : Int) * 549755813888 = (158544804697 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogK : Rat) * L2.lo))) = q11EdgeS002G007082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317089613067 : Int) * 1099511627776 = (317089613067 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082P08LogY * q11EdgeS002G007082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P08LogY) * q11EdgeS002G007082P08LogP6) / ((1 : Rat) - (q11EdgeS002G007082P08LogY ^ 2))))) + ((q11EdgeS002G007082P08LogUp - q11EdgeS002G007082P08LogDown) / q11EdgeS002G007082P08LogDown)) + ((q11EdgeS002G007082P08LogK : Rat) * L2.hi))) = q11EdgeS002G007082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082P08LogValue : QI := ⟨((158544804697 : Rat) / 549755813888), ((317089613067 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P08LogValue_exact : logI q11EdgeS002G007082P08LogArgument = q11EdgeS002G007082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P08LogArgument q11EdgeS002G007082P08LogK q11EdgeS002G007082P08LogPositive q11EdgeS002G007082P08LogValue q11EdgeS002G007082P08LogK_exact q11EdgeS002G007082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P08LogArgument = N3.frac (2103690416727211940372378417732873431928801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (2103690416727211940372378417732873431928801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103690416727211940372378417732873431928800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P08LogPositive.lo = N3.frac (158544804697) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G007082P08LogPositive.hi = N3.frac (317089613067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082P08LogValue.lo = N3.frac (158544804697) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G007082P08LogValue.hi = N3.frac (317089613067) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158544804697 : Int) * 549755813888 = (158544804697 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G007082P08LogPositive.lo = q11EdgeS002G007082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317089613067 : Int) * 1099511627776 = (317089613067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082P08LogPositive.hi = q11EdgeS002G007082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P08AtanMagnitude : Rat := ((1437593187289325715599 : Rat) / 192396061775000000000)
def q11EdgeS002G007082P08AtanReduced : Rat := ((192396061775000000000 : Rat) / 1437593187289325715599)
def q11EdgeS002G007082P08AtanRatio : Rat := ((-668008940189325715599 : Rat) / 5942768810932302862396)
def q11EdgeS002G007082P08AtanDown : Rat := ((-123592826941 : Rat) / 1099511627776)
def q11EdgeS002G007082P08AtanUp : Rat := ((-30898206735 : Rat) / 274877906944)
def q11EdgeS002G007082P08AtanIndex : Nat := 1
theorem q11EdgeS002G007082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P08AtanArgument = q11EdgeS002G007082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P08AtanArgument = N3.frac (1437593187289325715599) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (1437593187289325715599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437593187289325715599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P08AtanMagnitude = N3.frac (1437593187289325715599) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1437593187289325715599 : Int) * 192396061775000000000 = (1437593187289325715599 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082P08AtanArgument = q11EdgeS002G007082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P08AtanMagnitude = q11EdgeS002G007082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P08AtanMagnitude = N3.frac (1437593187289325715599) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (1437593187289325715599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1245197125514325715598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (1437593187289325715599 : Int) = (192396061775000000000 : Int) * 1 * (1437593187289325715599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P08AtanMagnitude) = N3.frac (192396061775000000000) (1437593187289325715599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P08AtanReduced = N3.frac (192396061775000000000) (1437593187289325715599) := rfl
  have hInt14 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 1437593187289325715599 = (192396061775000000000 : Int) * 1437593187289325715599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P08AtanMagnitude) = q11EdgeS002G007082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P08AtanIndex_exact : atIdx q11EdgeS002G007082P08AtanReduced = q11EdgeS002G007082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P08AtanReduced = N3.frac (192396061775000000000) (1437593187289325715599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1437593187289325715599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437593187289325715598 rfl
  have hInt12 : (1 : Int) * 1437593187289325715599 ≤ (192396061775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101575306910674284401 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G007082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1437593187289325715599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437593187289325715598 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (192396061775000000000 : Int) * 8 < (3 : Int) * 1437593187289325715599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2773611067667977146796 rfl
  have hBridge25 : q11EdgeS002G007082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G007082P08AtanIndex]
theorem q11EdgeS002G007082P08AtanRatio_exact : (q11EdgeS002G007082P08AtanReduced - (q11EdgeS002G007082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P08AtanReduced * ((q11EdgeS002G007082P08AtanIndex : Rat) / 4)) = q11EdgeS002G007082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P08AtanReduced = N3.frac (192396061775000000000) (1437593187289325715599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G007082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G007082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G007082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5750372749157302862396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 4 - (1 : Int) * 1437593187289325715599) * (5750372749157302862396 : Int) = (-668008940189325715599 : Int) * 1437593187289325715599 * 4 := rfl
  have hBridge16 : (q11EdgeS002G007082P08AtanReduced - ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-668008940189325715599) (5750372749157302862396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (1 : Int) * (1437593187289325715599 : Int) = (48099015443750000000 : Int) * 1437593187289325715599 * 4 := rfl
  have hBridge22 : (q11EdgeS002G007082P08AtanReduced * ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (48099015443750000000) (1437593187289325715599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1437593187289325715599 + (48099015443750000000 : Int) * 1) * (1437593187289325715599 : Int) = (1485692202733075715599 : Int) * 1 * 1437593187289325715599 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P08AtanReduced * ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1485692202733075715599) (1437593187289325715599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5750372749157302862396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1437593187289325715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5942768810932302862396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1485692202733075715599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-668008940189325715599 : Int) * 1437593187289325715599 * (5942768810932302862396 : Int) = (-668008940189325715599 : Int) * 5750372749157302862396 * (1485692202733075715599 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P08AtanReduced - ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P08AtanReduced * ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-668008940189325715599) (5942768810932302862396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P08AtanRatio = N3.frac (-668008940189325715599) (5942768810932302862396) := rfl
  have hInt35 : (5942768810932302862396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5942768810932302862396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-668008940189325715599 : Int) * 5942768810932302862396 = (-668008940189325715599 : Int) * 5942768810932302862396 := rfl
  have hBridge38 : ((q11EdgeS002G007082P08AtanReduced - ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P08AtanReduced * ((q11EdgeS002G007082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P08AtanDown_exact : rdn q11EdgeS002G007082P08AtanRatio = q11EdgeS002G007082P08AtanDown := by
  have hBridge1 : q11EdgeS002G007082P08AtanRatio = N3.frac (-668008940189325715599) (5942768810932302862396) := rfl
  have hInt2 : 0 < (5942768810932302862396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123592826941 : Int) * 5942768810932302862396 ≤ (-668008940189325715599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3442313360595239732812 rfl
  have hInt4 : (-668008940189325715599 : Int) * 1099511627776 < ((-123592826941 : Int)+1) * 5942768810932302862396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500455450337063129583 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P08AtanRatio) = N3.frac (-123592826941) 1099511627776 := root129_rdn_cert (-123592826941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123592826941 : Int) * 1099511627776 = (-123592826941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P08AtanRatio) = q11EdgeS002G007082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P08AtanUp_exact : rup q11EdgeS002G007082P08AtanRatio = q11EdgeS002G007082P08AtanUp := by
  have hBridge1 : q11EdgeS002G007082P08AtanRatio = N3.frac (-668008940189325715599) (5942768810932302862396) := rfl
  have hInt2 : 0 < (5942768810932302862396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123592826940 : Int)-1) * 5942768810932302862396 < (-668008940189325715599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3442313360595239732811 rfl
  have hInt4 : (-668008940189325715599 : Int) * 1099511627776 ≤ (-123592826940 : Int) * 5942768810932302862396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2500455450337063129584 rfl
  have hBridge5 : (rup q11EdgeS002G007082P08AtanRatio) = N3.frac (-123592826940) 1099511627776 := root129_rup_cert (-123592826940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P08AtanUp = N3.frac (-30898206735) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123592826940 : Int) * 274877906944 = (-30898206735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P08AtanRatio) = q11EdgeS002G007082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P08AtanH0 : Rat := ((8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G007082P08AtanH1 : Rat := ((2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G007082P08AtanH2 : Rat := ((1213481762322017187924700860604462770017137872621002585484041979155242938493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G007082P08AtanH3 : Rat := ((143281436248573576786645171468148492019329068207855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G007082P08AtanH4 : Rat := ((13160707333919509143010607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G007082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P08AtanP1 : Rat := ((15275186871267975417481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082P08AtanP2 : Rat := ((233331333952157519798784841008276116240385361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082P08AtanP3 : Rat := ((3564179729041440150181548806172194624023691347553433982266295895641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082P08AtanP4 : Rat := ((54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082P08AtanP5 : Rat := ((831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082P08AtanP6 : Rat := ((12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082P08AtanH6_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 6 0 = q11EdgeS002G007082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P08AtanH5_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 5 1 = q11EdgeS002G007082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15275186871267975417481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH6)) = q11EdgeS002G007082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P08AtanDown ^ 2) 5 0 q11EdgeS002G007082P08AtanH6 q11EdgeS002G007082P08AtanH5 q11EdgeS002G007082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_342d09c0681ac23b : q11EdgeS002G007082P08AtanH4 = N3.frac (13160707333919509143010607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanH4_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 4 2 = q11EdgeS002G007082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH4 = N3.frac (13160707333919509143010607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_342d09c0681ac23b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15275186871267975417481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15275186871267975417481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH5) = N3.frac (-15275186871267975417481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15275186871267975417481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13160707333919509143010607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH5)) = N3.frac (13160707333919509143010607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13160707333919509143010607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13160707333919509143010607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH5)) = q11EdgeS002G007082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P08AtanDown ^ 2) 4 1 q11EdgeS002G007082P08AtanH5 q11EdgeS002G007082P08AtanH4 q11EdgeS002G007082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d40bd88fb788c01f : q11EdgeS002G007082P08AtanH3 = N3.frac (143281436248573576786645171468148492019329068207855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanH3_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 3 3 = q11EdgeS002G007082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH3 = N3.frac (143281436248573576786645171468148492019329068207855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d40bd88fb788c01f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P08AtanH4 = N3.frac (13160707333919509143010607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_342d09c0681ac23b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15275186871267975417481 : Int) * (13160707333919509143010607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-201032263883687445074232424394789560944036220967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH4) = N3.frac (-201032263883687445074232424394789560944036220967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-201032263883687445074232424394789560944036220967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143281436248573576786645171468148492019329068207855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH4)) = N3.frac (143281436248573576786645171468148492019329068207855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143281436248573576786645171468148492019329068207855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143281436248573576786645171468148492019329068207855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH4)) = q11EdgeS002G007082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P08AtanDown ^ 2) 3 2 q11EdgeS002G007082P08AtanH4 q11EdgeS002G007082P08AtanH3 q11EdgeS002G007082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d58ea346a75e68fb : q11EdgeS002G007082P08AtanH2 = N3.frac (1213481762322017187924700860604462770017137872621002585484041979155242938493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanH2_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 2 4 = q11EdgeS002G007082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH2 = N3.frac (1213481762322017187924700860604462770017137872621002585484041979155242938493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d58ea346a75e68fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P08AtanH3 = N3.frac (143281436248573576786645171468148492019329068207855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d40bd88fb788c01f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15275186871267975417481 : Int) * (143281436248573576786645171468148492019329068207855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2188650713880630495304861482075952290261693582760270498846223668108513255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH3) = N3.frac (-2188650713880630495304861482075952290261693582760270498846223668108513255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2188650713880630495304861482075952290261693582760270498846223668108513255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213481762322017187924700860604462770017137872621002585484041979155242938493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH3)) = N3.frac (1213481762322017187924700860604462770017137872621002585484041979155242938493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213481762322017187924700860604462770017137872621002585484041979155242938493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213481762322017187924700860604462770017137872621002585484041979155242938493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH3)) = q11EdgeS002G007082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P08AtanDown ^ 2) 2 3 q11EdgeS002G007082P08AtanH3 q11EdgeS002G007082P08AtanH2 q11EdgeS002G007082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ec980cc66887808 : q11EdgeS002G007082P08AtanH1 = N3.frac (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanH1_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 1 5 = q11EdgeS002G007082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH1 = N3.frac (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ec980cc66887808
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P08AtanH2 = N3.frac (1213481762322017187924700860604462770017137872621002585484041979155242938493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d58ea346a75e68fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15275186871267975417481 : Int) * (1213481762322017187924700860604462770017137872621002585484041979155242938493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18536160684344402705087552494399870173686597773664273263583242587538889144711189851555638879996133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH2) = N3.frac (-18536160684344402705087552494399870173686597773664273263583242587538889144711189851555638879996133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18536160684344402705087552494399870173686597773664273263583242587538889144711189851555638879996133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH2)) = N3.frac (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH2)) = q11EdgeS002G007082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P08AtanDown ^ 2) 1 4 q11EdgeS002G007082P08AtanH2 q11EdgeS002G007082P08AtanH1 q11EdgeS002G007082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_614c0c3245e0d352 : q11EdgeS002G007082P08AtanH0 = N3.frac (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanH0_exact : hsum (-q11EdgeS002G007082P08AtanDown ^ 2) 0 6 = q11EdgeS002G007082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge8 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (-15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P08AtanH0 = N3.frac (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_614c0c3245e0d352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P08AtanH1 = N3.frac (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ec980cc66887808
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15275186871267975417481 : Int) * (2448528865804306742461162518131432822192437125548269676025249814447124894131928645424965571531749147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37401735984854612752727716448517375273197252958223632012427960607587947242265087465209399819738243899611121283313490638707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH1) = N3.frac (-37401735984854612752727716448517375273197252958223632012427960607587947242265087465209399819738243899611121283313490638707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37401735984854612752727716448517375273197252958223632012427960607587947242265087465209399819738243899611121283313490638707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH1)) = N3.frac (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P08AtanDown ^ 2)) * q11EdgeS002G007082P08AtanH1)) = q11EdgeS002G007082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P08AtanDown ^ 2) 0 5 q11EdgeS002G007082P08AtanH1 q11EdgeS002G007082P08AtanH0 q11EdgeS002G007082P08AtanH1_exact hBridge33
theorem q11EdgeS002G007082P08AtanP0_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b00a01212b2c36c : q11EdgeS002G007082P08AtanP1 = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanP1_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP1 = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b00a01212b2c36c
  have hBridge2 : q11EdgeS002G007082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge10 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15275186871267975417481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08AtanP0 * (q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15275186871267975417481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15275186871267975417481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P08AtanP0 * (q11EdgeS002G007082P08AtanDown ^ 2)) = q11EdgeS002G007082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08AtanDown ^ 2) 0 q11EdgeS002G007082P08AtanP0 q11EdgeS002G007082P08AtanP1 q11EdgeS002G007082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_795d87ad9327ccf8 : q11EdgeS002G007082P08AtanP2 = N3.frac (233331333952157519798784841008276116240385361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanP2_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP2 = N3.frac (233331333952157519798784841008276116240385361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_795d87ad9327ccf8
  have hBridge2 : q11EdgeS002G007082P08AtanP1 = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b00a01212b2c36c
  have hBridge3 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge10 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15275186871267975417481 : Int) * (15275186871267975417481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (233331333952157519798784841008276116240385361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08AtanP1 * (q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (233331333952157519798784841008276116240385361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233331333952157519798784841008276116240385361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (233331333952157519798784841008276116240385361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P08AtanP1 * (q11EdgeS002G007082P08AtanDown ^ 2)) = q11EdgeS002G007082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08AtanDown ^ 2) 1 q11EdgeS002G007082P08AtanP1 q11EdgeS002G007082P08AtanP2 q11EdgeS002G007082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_206801c5b67623f0 : q11EdgeS002G007082P08AtanP3 = N3.frac (3564179729041440150181548806172194624023691347553433982266295895641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanP3_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP3 = N3.frac (3564179729041440150181548806172194624023691347553433982266295895641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_206801c5b67623f0
  have hBridge2 : q11EdgeS002G007082P08AtanP2 = N3.frac (233331333952157519798784841008276116240385361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_795d87ad9327ccf8
  have hBridge3 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge10 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233331333952157519798784841008276116240385361 : Int) * (15275186871267975417481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3564179729041440150181548806172194624023691347553433982266295895641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08AtanP2 * (q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (3564179729041440150181548806172194624023691347553433982266295895641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3564179729041440150181548806172194624023691347553433982266295895641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3564179729041440150181548806172194624023691347553433982266295895641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P08AtanP2 * (q11EdgeS002G007082P08AtanDown ^ 2)) = q11EdgeS002G007082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08AtanDown ^ 2) 2 q11EdgeS002G007082P08AtanP2 q11EdgeS002G007082P08AtanP3 q11EdgeS002G007082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e499b237338fd81a : q11EdgeS002G007082P08AtanP4 = N3.frac (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanP4_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP4 = N3.frac (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e499b237338fd81a
  have hBridge2 : q11EdgeS002G007082P08AtanP3 = N3.frac (3564179729041440150181548806172194624023691347553433982266295895641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_206801c5b67623f0
  have hBridge3 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge10 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3564179729041440150181548806172194624023691347553433982266295895641 : Int) * (15275186871267975417481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08AtanP3 * (q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P08AtanP3 * (q11EdgeS002G007082P08AtanDown ^ 2)) = q11EdgeS002G007082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08AtanDown ^ 2) 3 q11EdgeS002G007082P08AtanP3 q11EdgeS002G007082P08AtanP4 q11EdgeS002G007082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf3ef2675009338c : q11EdgeS002G007082P08AtanP5 = N3.frac (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanP5_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP5 = N3.frac (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf3ef2675009338c
  have hBridge2 : q11EdgeS002G007082P08AtanP4 = N3.frac (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e499b237338fd81a
  have hBridge3 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge10 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54443511403893256547852659974681606965420642269051245257774688830249572322460873783100321 : Int) * (15275186871267975417481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08AtanP4 * (q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P08AtanP4 * (q11EdgeS002G007082P08AtanDown ^ 2)) = q11EdgeS002G007082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08AtanDown ^ 2) 4 q11EdgeS002G007082P08AtanP4 q11EdgeS002G007082P08AtanP5 q11EdgeS002G007082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a17762d37f64707 : q11EdgeS002G007082P08AtanP6 = N3.frac (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanP6_exact : (q11EdgeS002G007082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P08AtanP6 = N3.frac (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a17762d37f64707
  have hBridge2 : q11EdgeS002G007082P08AtanP5 = N3.frac (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf3ef2675009338c
  have hBridge3 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123592826941 : Int) * (-123592826941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15275186871267975417481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P08AtanDown ^ 2) = (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanDown) := pow_two q11EdgeS002G007082P08AtanDown
  have hBridge10 : (q11EdgeS002G007082P08AtanDown ^ 2) = N3.frac (15275186871267975417481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (831634810622478573402783614719855128534167188297209785330585100069673708493740314307335280420399947362480111401 : Int) * (15275186871267975417481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P08AtanP5 * (q11EdgeS002G007082P08AtanDown ^ 2)) = N3.frac (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P08AtanP5 * (q11EdgeS002G007082P08AtanDown ^ 2)) = q11EdgeS002G007082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P08AtanDown ^ 2) 5 q11EdgeS002G007082P08AtanP5 q11EdgeS002G007082P08AtanP6 q11EdgeS002G007082P08AtanP5_exact hBridge19
def q11EdgeS002G007082P08AtanSeries : QI := ⟨((-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829 : Rat) / (45045 * 2 ^ 520)), ((-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G007082P08AtanShifted : QI := ⟨((1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G007082P08AtanPositive : QI := ⟨((21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G007082P08AtanValue : QI := ⟨((790414064907 : Rat) / 549755813888), ((197603516227 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_333a18f463b1d02b : q11EdgeS002G007082P08AtanSeries.lo = N3.frac (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d12ee4a22c42d83e : q11EdgeS002G007082P08AtanSeries.hi = N3.frac (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanSeries_exact : atser q11EdgeS002G007082P08AtanRatio = q11EdgeS002G007082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P08AtanRatio q11EdgeS002G007082P08AtanDown q11EdgeS002G007082P08AtanUp q11EdgeS002G007082P08AtanH0 q11EdgeS002G007082P08AtanP6 q11EdgeS002G007082P08AtanSeries
    q11EdgeS002G007082P08AtanDown_exact q11EdgeS002G007082P08AtanUp_exact q11EdgeS002G007082P08AtanH0_exact q11EdgeS002G007082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P08AtanDown = N3.frac (-123592826941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P08AtanUp = N3.frac (-30898206735) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G007082P08AtanH0 = N3.frac (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_614c0c3245e0d352
  have hBridge7 : q11EdgeS002G007082P08AtanP6 = N3.frac (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a17762d37f64707
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-123592826941 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123592826940 rfl
  have hBridge11 : q11EdgeS002G007082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-123592826941 : Int) * (8910094091586283650405032214541918769279233319195035839945806709805756063046089651926511749295939342025793369602256573909133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1101223717089450159373846891047409350041607990924433077992714663503659416825716843657324293880536209693027288287476946742231050728352153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanH0) = N3.frac (-1101223717089450159373846891047409350041607990924433077992714663503659416825716843657324293880536209693027288287476946742231050728352153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G007082P08AtanDown) = N3.frac (123592826941) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-123592826941) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (123592826941 : Int) * (12703377140909913727489301135613241644329187544525306126671078645063902949026632209011880890874504965631744156754623648959242362800881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) = N3.frac (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) / (13 : Rat)) = N3.frac (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1101223717089450159373846891047409350041607990924433077992714663503659416825716843657324293880536209693027288287476946742231050728352153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanH0) - (((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) / (13 : Rat))) = N3.frac (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1101223717089450159373846891047409350041607990924433077992714663503659416825716843657324293880536209693027288287476946742231050728352153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1570046292542734338592825429682882146455591550225648892108705647409183721065068099008461935558757598366369308301762176847405576108125221475335021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17306871201893176499165778902461166930849158707178168605770565713183863828821754925871883087149521949001436950340663833323434000115189655392475513670121580112299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanH0) + (((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) / (13 : Rat))) = N3.frac (-17306871201893176499165778902461166930849158707178168605770565713183863828821754925871883087149521949001436950340663833323434000115189655392475513670121580112299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30898206735 : Int) * 1099511627776 - (-123592826941 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G007082P08AtanUp - q11EdgeS002G007082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17306871201893176499165778902461166930849158707178168605770565713183863828821754925871883087149521949001436950340663833323434000115189655392475513670121580112299 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanH0) + (((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P08AtanUp - q11EdgeS002G007082P08AtanDown)) = N3.frac (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G007082P08AtanSeries.lo = N3.frac (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_333a18f463b1d02b
  have hBridge53 : q11EdgeS002G007082P08AtanSeries.hi = N3.frac (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d12ee4a22c42d83e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanH0) - (((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) / (13 : Rat))) = q11EdgeS002G007082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G007082P08AtanDown * q11EdgeS002G007082P08AtanH0) + (((-q11EdgeS002G007082P08AtanDown) * q11EdgeS002G007082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P08AtanUp - q11EdgeS002G007082P08AtanDown)) = q11EdgeS002G007082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ca14fbcbd3877548 : q11EdgeS002G007082P08AtanShifted.lo = N3.frac (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9a035c864a6476d : q11EdgeS002G007082P08AtanShifted.hi = N3.frac (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanShifted_exact : atanS q11EdgeS002G007082P08AtanReduced = q11EdgeS002G007082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P08AtanReduced q11EdgeS002G007082P08AtanRatio q11EdgeS002G007082P08AtanIndex q11EdgeS002G007082P08AtanSeries q11EdgeS002G007082P08AtanShifted
    q11EdgeS002G007082P08AtanIndex_exact q11EdgeS002G007082P08AtanRatio_exact q11EdgeS002G007082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G007082P08AtanSeries.lo = N3.frac (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_333a18f463b1d02b
  have hBridge9 : q11EdgeS002G007082P08AtanSeries.hi = N3.frac (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d12ee4a22c42d83e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17306871201904056919973100051427615211076861080453105855213629460006177158958300569058864009075650590214859140497342772629965212000742176034904821454945651807829 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G007082P08AtanSeries.lo) = N3.frac (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17306871201752557335716795032398582883633125530935723002434222087693413103575430055896746744791202760588941954499769429211070238786864201328001972858499739134379 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G007082P08AtanSeries.hi) = N3.frac (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G007082P08AtanShifted.lo = N3.frac (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca14fbcbd3877548
  have hBridge21 : q11EdgeS002G007082P08AtanShifted.hi = N3.frac (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9a035c864a6476d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G007082P08AtanSeries.lo) = q11EdgeS002G007082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G007082P08AtanSeries.hi) = q11EdgeS002G007082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G007082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_81851e0cd0744626 : q11EdgeS002G007082P08AtanPositive.lo = N3.frac (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca7592e4191502a1 : q11EdgeS002G007082P08AtanPositive.hi = N3.frac (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P08AtanPositive_exact : atanP q11EdgeS002G007082P08AtanMagnitude = q11EdgeS002G007082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P08AtanMagnitude q11EdgeS002G007082P08AtanReduced q11EdgeS002G007082P08AtanShifted q11EdgeS002G007082P08AtanPositive
    q11EdgeS002G007082P08AtanReduced_exact q11EdgeS002G007082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P08AtanMagnitude = N3.frac (1437593187289325715599) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (1437593187289325715599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1245197125514325715598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P08AtanShifted.lo = N3.frac (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca14fbcbd3877548
  have hBridge24 : q11EdgeS002G007082P08AtanShifted.hi = N3.frac (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9a035c864a6476d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1961695590166261520796967996511222013326293768196524373052690028005612243295915113367129099577412524600662890766344509902681875557165051103821895617146061377128423577166910533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P08AtanShifted.hi) = N3.frac (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1961695590151813394522331744143285340919611251048315353367773618951073588248589586206376797695565596338545706603139500075273343837908914213678977169089540066895555658735315899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P08AtanShifted.lo) = N3.frac (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P08AtanPositive.lo = N3.frac (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81851e0cd0744626
  have hBridge46 : q11EdgeS002G007082P08AtanPositive.hi = N3.frac (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca7592e4191502a1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P08AtanShifted.hi) = q11EdgeS002G007082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P08AtanShifted.lo) = q11EdgeS002G007082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P08AtanValue_exact : atanI q11EdgeS002G007082P08AtanArgument = q11EdgeS002G007082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P08AtanArgument q11EdgeS002G007082P08AtanMagnitude q11EdgeS002G007082P08AtanPositive q11EdgeS002G007082P08AtanValue
    q11EdgeS002G007082P08AtanMagnitude_exact q11EdgeS002G007082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P08AtanArgument = N3.frac (1437593187289325715599) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (1437593187289325715599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437593187289325715599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P08AtanPositive.lo = N3.frac (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81851e0cd0744626
  have hBridge10 : q11EdgeS002G007082P08AtanPositive.hi = N3.frac (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca7592e4191502a1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1580828129814 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1447514544235388182522227605112075047820697296099492715858203501364256099591037111391514889916810787520555994314243758638383575945436835878376250987804688072957197164899991552 rfl
  have hInt13 : (21199677388294235409176000631354176443603139045735402184835092298667004910888786539241476848122474826886013935231508584507547339902567044303281876361468882766356496154979101627 : Int) * 1099511627776 < ((1580828129814 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13297473449032782870952185384247845333339166800301492628369282466224778586313819421080175240965224488365613074338350581222635556165503917130342101538539503927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P08AtanPositive.lo) = N3.frac (1580828129814) 1099511627776 := root129_rdn_cert (1580828129814 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1580828129816 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2588409470567146542497512189588795387815187009660377603243113200783284004882333170307157325189214549201401190320955916961586848122985372759399639724188813213317128443444330495 rfl
  have hInt17 : (21199677388308683535524361823688453971277193627830410806425808028203548492657249496240174323433846037810489570049123770714386716965086152892729890470080107841632955836042417221 : Int) * 1099511627776 ≤ (1580828129816 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12156578522701024510976900799771124993344677086740607740984372766805750681022523362164532805692820726684767878331638422899432283987955380249318712802155378786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G007082P08AtanPositive.hi) = N3.frac (1580828129816) 1099511627776 := root129_rup_cert (1580828129816 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P08AtanValue.lo = N3.frac (790414064907) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G007082P08AtanValue.hi = N3.frac (197603516227) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580828129814 : Int) * 549755813888 = (790414064907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P08AtanPositive.lo) = q11EdgeS002G007082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580828129816 : Int) * 137438953472 = (197603516227 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P08AtanPositive.hi) = q11EdgeS002G007082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P08 : EV := ⟨⟨((-417546674105 : Rat) / 549755813888), ((-417546673053 : Rat) / 549755813888)⟩, ⟨((158544804697 : Rat) / 1099511627776), ((317089613067 : Rat) / 2199023255552)⟩, ⟨((790414064907 : Rat) / 549755813888), ((197603516227 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G007082P08AtU_exact : edge q11EdgeS002G007082P08U q11EdgeS002G007082Y = q11EdgeS002G007082P08 := by
  refine q11Edge082_exact q11EdgeS002G007082P08U q11EdgeS002G007082Y q11EdgeS002G007082P08LogArgument q11EdgeS002G007082P08AtanArgument q11EdgeS002G007082P08LogValue q11EdgeS002G007082P08AtanValue q11EdgeS002G007082P08
    q11EdgeS002G007082P08LogArgument_exact q11EdgeS002G007082P08AtanArgument_exact q11EdgeS002G007082P08LogValue_exact q11EdgeS002G007082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P08U = N3.frac (1437593187289325715599) (1255646916662387005000) := rfl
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
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (1437593187289325715599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437593187289325715599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P08LogValue.lo = N3.frac (158544804697) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G007082P08LogValue.hi = N3.frac (317089613067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158544804697 : Int) * (1099511627776 : Int) = (158544804697 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) = N3.frac (158544804697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317089613067 : Int) * (2199023255552 : Int) = (317089613067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) = N3.frac (317089613067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P08AtanValue.lo = N3.frac (790414064907) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G007082P08AtanValue.hi = N3.frac (197603516227) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158544804697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940966823079 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940966823079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1437593187289325715599 : Int) * (-940966823079 : Int) * (1380598385251376552901219450880000 : Int) = (-1352727494323650662215249303509321 : Int) * 1255646916662387005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1352727494323650662215249303509321) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (790414064907 : Int) * (2157184976955275863908155392 : Int) = (475226728936487598843515625 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.lo) = N3.frac (475226728936487598843515625) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380598385251376552901219450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1352727494323650662215249303509321 : Int) * 2157184976955275863908155392 + (475226728936487598843515625 : Int) * 1380598385251376552901219450880000) * (1380598385251376552901219450880000 : Int) = (-1048582387804298598955399303509321 : Int) * 1380598385251376552901219450880000 * 2157184976955275863908155392 := rfl
  have hBridge57 : ((q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.lo)) = N3.frac (-1048582387804298598955399303509321) (1380598385251376552901219450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317089613067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881933642485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881933642485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1437593187289325715599 : Int) * (-1881933642485 : Int) * (552239354100550621160487780352000 : Int) = (-541090996673404309503361050724703 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) - (1 : Rat))) = N3.frac (-541090996673404309503361050724703) (552239354100550621160487780352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539296244238818965977038848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (197603516227 : Int) * (539296244238818965977038848 : Int) = (118806682234272209134140625 : Int) * 251129383332477401 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.hi) = N3.frac (118806682234272209134140625) (539296244238818965977038848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539296244238818965977038848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-541090996673404309503361050724703 : Int) * 539296244238818965977038848 + (118806682234272209134140625 : Int) * 552239354100550621160487780352000) * (552239354100550621160487780352000 : Int) = (-419432954065509567350001050724703 : Int) * 552239354100550621160487780352000 * 539296244238818965977038848 := rfl
  have hBridge77 : ((q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.hi)) = N3.frac (-419432954065509567350001050724703) (552239354100550621160487780352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380598385251376552901219450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-835093348210 : Int) * 1380598385251376552901219450880000 ≤ (-1048582387804298598955399303509321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942285006360239201766629026299904 rfl
  have hInt80 : (-1048582387804298598955399303509321 : Int) * 1099511627776 < ((-835093348210 : Int)+1) * 1380598385251376552901219450880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438313378891137351134590424580095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.lo))) = N3.frac (-835093348210) 1099511627776 := root129_rdn_cert (-835093348210 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552239354100550621160487780352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-835093346106 : Int)-1) * 552239354100550621160487780352000 < (-419432954065509567350001050724703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332588220147901952808390305513471 rfl
  have hInt84 : (-419432954065509567350001050724703 : Int) * 1099511627776 ≤ (-835093346106 : Int) * 552239354100550621160487780352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219651133952648668352097474838528 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.hi))) = N3.frac (-835093346106) 1099511627776 := root129_rup_cert (-835093346106 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P08.g.lo = N3.frac (-417546674105) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-835093348210 : Int) * 549755813888 = (-417546674105 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.lo))) = q11EdgeS002G007082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P08.g.hi = N3.frac (-417546673053) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-835093346106 : Int) * 549755813888 = (-417546673053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P08AtanValue.hi))) = q11EdgeS002G007082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P08.l.lo = N3.frac (158544804697) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158544804697 : Int) * 1099511627776 = (158544804697 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.lo) = q11EdgeS002G007082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P08.l.hi = N3.frac (317089613067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317089613067 : Int) * 2199023255552 = (317089613067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P08LogValue.hi) = q11EdgeS002G007082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P08.a.lo = N3.frac (790414064907) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (790414064907 : Int) * 549755813888 = (790414064907 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G007082P08AtanValue.lo = q11EdgeS002G007082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P08.a.hi = N3.frac (197603516227) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (197603516227 : Int) * 137438953472 = (197603516227 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G007082P08AtanValue.hi = q11EdgeS002G007082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P08_exact : edge (q11EdgeS002G007082X - pinnedEdge 8) q11EdgeS002G007082Y = q11EdgeS002G007082P08 := by
  rw [q11EdgeS002G007082P08U_exact]
  exact q11EdgeS002G007082P08AtU_exact

end Li2Lean.P0.Q11Data
end
