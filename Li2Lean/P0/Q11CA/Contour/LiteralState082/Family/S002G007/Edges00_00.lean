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
def q11EdgeS002G007082P00U : Rat := ((2693240103951712720599 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082P00LogArgument : Rat := ((7290558502120361957361304065943950238918801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082P00AtanArgument : Rat := ((2693240103951712720599 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082P00U_exact : q11EdgeS002G007082X - pinnedEdge 0 = q11EdgeS002G007082P00U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (8 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (2693240103951712720599 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 0) = N3.frac (2693240103951712720599) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P00U = N3.frac (2693240103951712720599) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2693240103951712720599 : Int) * 1255646916662387005000 = (2693240103951712720599 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 0) = q11EdgeS002G007082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P00LogArgument_exact : q11EdgeS002G007082P00U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P00LogArgument := by
  have hBridge1 : q11EdgeS002G007082P00U = N3.frac (2693240103951712720599) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2693240103951712720599 : Int) * (2693240103951712720599 : Int) * (1576649179323759456492209704392870025000000 : Int) = (7253542257533832341210679065943950238918801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082P00U * q11EdgeS002G007082P00U) = N3.frac (7253542257533832341210679065943950238918801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00U ^ 2) = (q11EdgeS002G007082P00U * q11EdgeS002G007082P00U) := pow_two q11EdgeS002G007082P00U
  have hBridge8 : (q11EdgeS002G007082P00U ^ 2) = N3.frac (7253542257533832341210679065943950238918801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7253542257533832341210679065943950238918801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (7290558502120361957361304065943950238918801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P00U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (7290558502120361957361304065943950238918801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P00LogArgument = N3.frac (7290558502120361957361304065943950238918801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7290558502120361957361304065943950238918801 : Int) * 1576649179323759456492209704392870025000000 = (7290558502120361957361304065943950238918801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P00U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P00AtanArgument_exact : q11EdgeS002G007082P00U / q11EdgeS002G007082Y = q11EdgeS002G007082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P00U = N3.frac (2693240103951712720599) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2693240103951712720599 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (2693240103951712720599 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P00U / q11EdgeS002G007082Y) = N3.frac (2693240103951712720599) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P00AtanArgument = N3.frac (2693240103951712720599) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2693240103951712720599 : Int) * 192396061775000000000 = (2693240103951712720599 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P00U / q11EdgeS002G007082Y) = q11EdgeS002G007082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P00LogK : Int := 2
def q11EdgeS002G007082P00LogDown : Rat := ((635529288251 : Rat) / 549755813888)
def q11EdgeS002G007082P00LogUp : Rat := ((1271058576503 : Rat) / 1099511627776)
def q11EdgeS002G007082P00LogY : Rat := ((85773474363 : Rat) / 1185285102139)
theorem q11EdgeS002G007082P00LogK_exact : logRed q11EdgeS002G007082P00LogArgument = q11EdgeS002G007082P00LogK := by
  have hBridge1 : q11EdgeS002G007082P00LogArgument = N3.frac (7290558502120361957361304065943950238918801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (137717291875851488529825353327885707521201 : Int) * 7290558502120361957361304065943950238918801 + (-636816348456872031987655447110518578539281 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P00LogArgument.num = (7290558502120361957361304065943950238918801 : Int) ∧ q11EdgeS002G007082P00LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (137717291875851488529825353327885707521201) (-636816348456872031987655447110518578539281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7290558502120361957361304065943950238918801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7290558502120361957361304065943950238918801 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7290558502120361957361304065943950238918801 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7290558502120361957361304065943950238918801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (7290558502120361957361304065943950238918801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P00LogArgument / pow2z (2 : Int)) = N3.frac (7290558502120361957361304065943950238918801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7290558502120361957361304065943950238918801 : Int) * 3 ≤ (4 : Int) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3354711362819065431791443072454069683243597 rfl
  have hBridge42 : (q11EdgeS002G007082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6306596717295037825968838817571480100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6306596717295037825968838817571480099999999 rfl
  have hInt45 : (2 : Int) * 6306596717295037825968838817571480100000000 ≤ (7290558502120361957361304065943950238918801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9258482071771010220146234562688890516756403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7290558502120361957361304065943950238918801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G007082P00LogDown_exact : rdn (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK) = q11EdgeS002G007082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogArgument = N3.frac (7290558502120361957361304065943950238918801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7290558502120361957361304065943950238918801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (7290558502120361957361304065943950238918801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK) = N3.frac (7290558502120361957361304065943950238918801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6306596717295037825968838817571480100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271058576502 : Int) * 6306596717295037825968838817571480100000000 ≤ (7290558502120361957361304065943950238918801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5298620188435862827833612633934383600216576 rfl
  have hInt18 : (7290558502120361957361304065943950238918801 : Int) * 1099511627776 < ((1271058576502 : Int)+1) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007976528859174998135226183637096499783423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK)) = N3.frac (1271058576502) 1099511627776 := root129_rdn_cert (1271058576502 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P00LogDown = N3.frac (635529288251) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271058576502 : Int) * 549755813888 = (635529288251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK)) = q11EdgeS002G007082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P00LogUp_exact : rup (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK) = q11EdgeS002G007082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogArgument = N3.frac (7290558502120361957361304065943950238918801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7290558502120361957361304065943950238918801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (7290558502120361957361304065943950238918801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK) = N3.frac (7290558502120361957361304065943950238918801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6306596717295037825968838817571480100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271058576503 : Int)-1) * 6306596717295037825968838817571480100000000 < (7290558502120361957361304065943950238918801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5298620188435862827833612633934383600216575 rfl
  have hInt18 : (7290558502120361957361304065943950238918801 : Int) * 1099511627776 ≤ (1271058576503 : Int) * 6306596717295037825968838817571480100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1007976528859174998135226183637096499783424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK)) = N3.frac (1271058576503) 1099511627776 := root129_rup_cert (1271058576503 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P00LogUp = N3.frac (1271058576503) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271058576503 : Int) * 1099511627776 = (1271058576503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P00LogArgument / pow2z q11EdgeS002G007082P00LogK)) = q11EdgeS002G007082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P00LogY_exact : logCoordinate q11EdgeS002G007082P00LogDown = q11EdgeS002G007082P00LogY := by
  have hBridge1 : q11EdgeS002G007082P00LogDown = N3.frac (635529288251) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((635529288251 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (85773474363 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P00LogDown - (1 : Rat)) = N3.frac (85773474363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((635529288251 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185285102139 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P00LogDown + (1 : Rat)) = N3.frac (1185285102139) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85773474363 : Int) * 549755813888 * (1185285102139 : Int) = (85773474363 : Int) * 549755813888 * (1185285102139 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P00LogDown - (1 : Rat)) / (q11EdgeS002G007082P00LogDown + (1 : Rat))) = N3.frac (85773474363) (1185285102139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P00LogDown = ((q11EdgeS002G007082P00LogDown - (1 : Rat)) / (q11EdgeS002G007082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P00LogDown = N3.frac (85773474363) (1185285102139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt23 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85773474363 : Int) * 1185285102139 = (85773474363 : Int) * 1185285102139 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P00LogDown = q11EdgeS002G007082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P00LogH0 : Rat := ((2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332 : Rat) / 2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385)
def q11EdgeS002G007082P00LogH1 : Rat := ((1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689 : Rat) / 4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555)
def q11EdgeS002G007082P00LogH2 : Rat := ((214316573805694894599043953927500867834849243570757607544037441955287570272 : Rat) / 1067573252458042939421531972750480236235156206288431001338505882063252446985)
def q11EdgeS002G007082P00LogH3 : Rat := ((21800016950116847450701019890594161991621476821575 : Rat) / 151978456088451391913235553794496487657077978684157)
def q11EdgeS002G007082P00LogH4 : Rat := ((15520122307017958250430452 : Rat) / 139085176561913306575156779)
def q11EdgeS002G007082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P00LogP1 : Rat := ((7357088904300218255769 : Rat) / 1404900773352659662375321)
def q11EdgeS002G007082P00LogP2 : Rat := ((54126757145777386012682818775448980701781361 : Rat) / 1973746182966901193678383815512941398143869853041)
def q11EdgeS002G007082P00LogP3 : Rat := ((398215364422951357708771112976590417104185401513256085750614921609 : Rat) / 2772917538852059582913070059092156457753652483866054548931184109255201161)
def q11EdgeS002G007082P00LogP4 : Rat := ((2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321 : Rat) / 3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681)
def q11EdgeS002G007082P00LogP5 : Rat := ((21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849 : Rat) / 5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601)
def q11EdgeS002G007082P00LogP6 : Rat := ((158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881 : Rat) / 7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921)
theorem q11EdgeS002G007082P00LogH6_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 6 0 = q11EdgeS002G007082P00LogH6 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P00LogH5_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 5 1 = q11EdgeS002G007082P00LogH5 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7357088904300218255769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1404900773352659662375321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH6)) = q11EdgeS002G007082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 5 0 q11EdgeS002G007082P00LogH6 q11EdgeS002G007082P00LogH5 q11EdgeS002G007082P00LogH6_exact hBridge32
theorem q11EdgeS002G007082P00LogH4_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 4 2 = q11EdgeS002G007082P00LogH4 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH4 = N3.frac (15520122307017958250430452) (139085176561913306575156779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15453908506879256286128531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7357088904300218255769 : Int) * (1 : Int) * (15453908506879256286128531 : Int) = (7357088904300218255769 : Int) * 1404900773352659662375321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH5) = N3.frac (7357088904300218255769) (15453908506879256286128531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15453908506879256286128531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139085176561913306575156779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15453908506879256286128531 + (7357088904300218255769 : Int) * 9) * (139085176561913306575156779 : Int) = (15520122307017958250430452 : Int) * 9 * 15453908506879256286128531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH5)) = N3.frac (15520122307017958250430452) (139085176561913306575156779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139085176561913306575156779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139085176561913306575156779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15520122307017958250430452 : Int) * 139085176561913306575156779 = (15520122307017958250430452 : Int) * 139085176561913306575156779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH5)) = q11EdgeS002G007082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 4 1 q11EdgeS002G007082P00LogH5 q11EdgeS002G007082P00LogH4 q11EdgeS002G007082P00LogH5_exact hBridge32
theorem q11EdgeS002G007082P00LogH3_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 3 3 = q11EdgeS002G007082P00LogH3 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH3 = N3.frac (21800016950116847450701019890594161991621476821575) (151978456088451391913235553794496487657077978684157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P00LogH4 = N3.frac (15520122307017958250430452) (139085176561913306575156779) := rfl
  have hInt19 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139085176561913306575156779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21711208012635913130462221970642355379582568383451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7357088904300218255769 : Int) * (15520122307017958250430452 : Int) * (21711208012635913130462221970642355379582568383451 : Int) = (12686991068704902891256845707400944576986919732 : Int) * 1404900773352659662375321 * 139085176561913306575156779 := rfl
  have hBridge23 : ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH4) = N3.frac (12686991068704902891256845707400944576986919732) (21711208012635913130462221970642355379582568383451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21711208012635913130462221970642355379582568383451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151978456088451391913235553794496487657077978684157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21711208012635913130462221970642355379582568383451 + (12686991068704902891256845707400944576986919732 : Int) * 7) * (151978456088451391913235553794496487657077978684157 : Int) = (21800016950116847450701019890594161991621476821575 : Int) * 7 * 21711208012635913130462221970642355379582568383451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH4)) = N3.frac (21800016950116847450701019890594161991621476821575) (151978456088451391913235553794496487657077978684157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151978456088451391913235553794496487657077978684157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151978456088451391913235553794496487657077978684157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21800016950116847450701019890594161991621476821575 : Int) * 151978456088451391913235553794496487657077978684157 = (21800016950116847450701019890594161991621476821575 : Int) * 151978456088451391913235553794496487657077978684157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH4)) = q11EdgeS002G007082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 3 2 q11EdgeS002G007082P00LogH4 q11EdgeS002G007082P00LogH3 q11EdgeS002G007082P00LogH4_exact hBridge32
theorem q11EdgeS002G007082P00LogH2_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 2 4 = q11EdgeS002G007082P00LogH2 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH2 = N3.frac (214316573805694894599043953927500867834849243570757607544037441955287570272) (1067573252458042939421531972750480236235156206288431001338505882063252446985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P00LogH3 = N3.frac (21800016950116847450701019890594161991621476821575) (151978456088451391913235553794496487657077978684157) := rfl
  have hInt19 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151978456088451391913235553794496487657077978684157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213514650491608587884306394550096047247031241257686200267701176412650489397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7357088904300218255769 : Int) * (21800016950116847450701019890594161991621476821575 : Int) * (213514650491608587884306394550096047247031241257686200267701176412650489397 : Int) = (160384662817261342947511875480964117563600462614281455267253108527416175 : Int) * 1404900773352659662375321 * 151978456088451391913235553794496487657077978684157 := rfl
  have hBridge23 : ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH3) = N3.frac (160384662817261342947511875480964117563600462614281455267253108527416175) (213514650491608587884306394550096047247031241257686200267701176412650489397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213514650491608587884306394550096047247031241257686200267701176412650489397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1067573252458042939421531972750480236235156206288431001338505882063252446985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213514650491608587884306394550096047247031241257686200267701176412650489397 + (160384662817261342947511875480964117563600462614281455267253108527416175 : Int) * 5) * (1067573252458042939421531972750480236235156206288431001338505882063252446985 : Int) = (214316573805694894599043953927500867834849243570757607544037441955287570272 : Int) * 5 * 213514650491608587884306394550096047247031241257686200267701176412650489397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH3)) = N3.frac (214316573805694894599043953927500867834849243570757607544037441955287570272) (1067573252458042939421531972750480236235156206288431001338505882063252446985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1067573252458042939421531972750480236235156206288431001338505882063252446985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1067573252458042939421531972750480236235156206288431001338505882063252446985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214316573805694894599043953927500867834849243570757607544037441955287570272 : Int) * 1067573252458042939421531972750480236235156206288431001338505882063252446985 = (214316573805694894599043953927500867834849243570757607544037441955287570272 : Int) * 1067573252458042939421531972750480236235156206288431001338505882063252446985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH3)) = q11EdgeS002G007082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 2 3 q11EdgeS002G007082P00LogH3 q11EdgeS002G007082P00LogH2 q11EdgeS002G007082P00LogH3_exact hBridge32
theorem q11EdgeS002G007082P00LogH1_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 1 5 = q11EdgeS002G007082P00LogH1 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH1 = N3.frac (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689) (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P00LogH2 = N3.frac (214316573805694894599043953927500867834849243570757607544037441955287570272) (1067573252458042939421531972750480236235156206288431001338505882063252446985) := rfl
  have hInt19 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1067573252458042939421531972750480236235156206288431001338505882063252446985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1499834487988918698433279194245053695106999935983417507708526362318449441470175856141264990724857185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7357088904300218255769 : Int) * (214316573805694894599043953927500867834849243570757607544037441955287570272 : Int) * (1499834487988918698433279194245053695106999935983417507708526362318449441470175856141264990724857185 : Int) = (1576746087153516709034409678023817129661219382009826368793706441840548604057096477121865856899168 : Int) * 1404900773352659662375321 * 1067573252458042939421531972750480236235156206288431001338505882063252446985 := rfl
  have hBridge23 : ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH2) = N3.frac (1576746087153516709034409678023817129661219382009826368793706441840548604057096477121865856899168) (1499834487988918698433279194245053695106999935983417507708526362318449441470175856141264990724857185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1499834487988918698433279194245053695106999935983417507708526362318449441470175856141264990724857185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1499834487988918698433279194245053695106999935983417507708526362318449441470175856141264990724857185 + (1576746087153516709034409678023817129661219382009826368793706441840548604057096477121865856899168 : Int) * 3) * (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 : Int) = (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689 : Int) * 3 * 1499834487988918698433279194245053695106999935983417507708526362318449441470175856141264990724857185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH2)) = N3.frac (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689) (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689 : Int) * 4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 = (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689 : Int) * 4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH2)) = q11EdgeS002G007082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 1 4 q11EdgeS002G007082P00LogH2 q11EdgeS002G007082P00LogH1 q11EdgeS002G007082P00LogH2_exact hBridge32
theorem q11EdgeS002G007082P00LogH0_exact : hsum (q11EdgeS002G007082P00LogY ^ 2) 0 6 = q11EdgeS002G007082P00LogH0 := by
  have hBridge1 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt2 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge6 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge8 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P00LogH0 = N3.frac (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332) (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P00LogH1 = N3.frac (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689) (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555) := rfl
  have hInt19 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7357088904300218255769 : Int) * (1504564726250379248560382423279125146495983594129446986814907481643971087282347145572630588295554689 : Int) * (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) = (3689738817766053497727299775293677941835146597948361587715257445790522543242677694749015315236129586963379543795976416947 : Int) * 1404900773352659662375321 * 4499503463966756095299837582735161085320999807950252523125579086955348324410527568423794972174571555 := rfl
  have hBridge23 : ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH1) = N3.frac (3689738817766053497727299775293677941835146597948361587715257445790522543242677694749015315236129586963379543795976416947) (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 + (3689738817766053497727299775293677941835146597948361587715257445790522543242677694749015315236129586963379543795976416947 : Int) * 1) * (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) = (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332 : Int) * 1 * 2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH1)) = N3.frac (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332) (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332 : Int) * 2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 = (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332 : Int) * 2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P00LogY ^ 2) * q11EdgeS002G007082P00LogH1)) = q11EdgeS002G007082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 0 5 q11EdgeS002G007082P00LogH1 q11EdgeS002G007082P00LogH0 q11EdgeS002G007082P00LogH1_exact hBridge32
theorem q11EdgeS002G007082P00LogP0_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P00LogP0 := by
  have hBridge1 : q11EdgeS002G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P00LogP1_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P00LogP1 := by
  have hBridge1 : q11EdgeS002G007082P00LogP1 = N3.frac (7357088904300218255769) (1404900773352659662375321) := rfl
  have hBridge2 : q11EdgeS002G007082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt4 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge8 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge10 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7357088904300218255769 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1 * 1404900773352659662375321 := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogP0 * (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7357088904300218255769 : Int) * 1404900773352659662375321 = (7357088904300218255769 : Int) * 1404900773352659662375321 := rfl
  have hBridge19 : (q11EdgeS002G007082P00LogP0 * (q11EdgeS002G007082P00LogY ^ 2)) = q11EdgeS002G007082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 0 q11EdgeS002G007082P00LogP0 q11EdgeS002G007082P00LogP1 q11EdgeS002G007082P00LogP0_exact hBridge19
theorem q11EdgeS002G007082P00LogP2_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P00LogP2 := by
  have hBridge1 : q11EdgeS002G007082P00LogP2 = N3.frac (54126757145777386012682818775448980701781361) (1973746182966901193678383815512941398143869853041) := rfl
  have hBridge2 : q11EdgeS002G007082P00LogP1 = N3.frac (7357088904300218255769) (1404900773352659662375321) := rfl
  have hBridge3 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt4 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge8 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge10 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge9.trans hBridge8
  have hInt11 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1973746182966901193678383815512941398143869853041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7357088904300218255769 : Int) * (7357088904300218255769 : Int) * (1973746182966901193678383815512941398143869853041 : Int) = (54126757145777386012682818775448980701781361 : Int) * 1404900773352659662375321 * 1404900773352659662375321 := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogP1 * (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (54126757145777386012682818775448980701781361) (1973746182966901193678383815512941398143869853041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1973746182966901193678383815512941398143869853041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1973746182966901193678383815512941398143869853041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54126757145777386012682818775448980701781361 : Int) * 1973746182966901193678383815512941398143869853041 = (54126757145777386012682818775448980701781361 : Int) * 1973746182966901193678383815512941398143869853041 := rfl
  have hBridge19 : (q11EdgeS002G007082P00LogP1 * (q11EdgeS002G007082P00LogY ^ 2)) = q11EdgeS002G007082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 1 q11EdgeS002G007082P00LogP1 q11EdgeS002G007082P00LogP2 q11EdgeS002G007082P00LogP1_exact hBridge19
theorem q11EdgeS002G007082P00LogP3_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P00LogP3 := by
  have hBridge1 : q11EdgeS002G007082P00LogP3 = N3.frac (398215364422951357708771112976590417104185401513256085750614921609) (2772917538852059582913070059092156457753652483866054548931184109255201161) := rfl
  have hBridge2 : q11EdgeS002G007082P00LogP2 = N3.frac (54126757145777386012682818775448980701781361) (1973746182966901193678383815512941398143869853041) := rfl
  have hBridge3 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt4 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge8 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge10 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge9.trans hBridge8
  have hInt11 : (1973746182966901193678383815512941398143869853041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2772917538852059582913070059092156457753652483866054548931184109255201161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54126757145777386012682818775448980701781361 : Int) * (7357088904300218255769 : Int) * (2772917538852059582913070059092156457753652483866054548931184109255201161 : Int) = (398215364422951357708771112976590417104185401513256085750614921609 : Int) * 1973746182966901193678383815512941398143869853041 * 1404900773352659662375321 := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogP2 * (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (398215364422951357708771112976590417104185401513256085750614921609) (2772917538852059582913070059092156457753652483866054548931184109255201161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2772917538852059582913070059092156457753652483866054548931184109255201161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2772917538852059582913070059092156457753652483866054548931184109255201161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398215364422951357708771112976590417104185401513256085750614921609 : Int) * 2772917538852059582913070059092156457753652483866054548931184109255201161 = (398215364422951357708771112976590417104185401513256085750614921609 : Int) * 2772917538852059582913070059092156457753652483866054548931184109255201161 := rfl
  have hBridge19 : (q11EdgeS002G007082P00LogP2 * (q11EdgeS002G007082P00LogY ^ 2)) = q11EdgeS002G007082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 2 q11EdgeS002G007082P00LogP2 q11EdgeS002G007082P00LogP3 q11EdgeS002G007082P00LogP2_exact hBridge19
theorem q11EdgeS002G007082P00LogP4_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P00LogP4 := by
  have hBridge1 : q11EdgeS002G007082P00LogP4 = N3.frac (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321) (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681) := rfl
  have hBridge2 : q11EdgeS002G007082P00LogP3 = N3.frac (398215364422951357708771112976590417104185401513256085750614921609) (2772917538852059582913070059092156457753652483866054548931184109255201161) := rfl
  have hBridge3 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt4 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge8 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge10 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge9.trans hBridge8
  have hInt11 : (2772917538852059582913070059092156457753652483866054548931184109255201161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398215364422951357708771112976590417104185401513256085750614921609 : Int) * (7357088904300218255769 : Int) * (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 : Int) = (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321 : Int) * 2772917538852059582913070059092156457753652483866054548931184109255201161 * 1404900773352659662375321 := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogP3 * (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321) (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321 : Int) * 3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 = (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321 : Int) * 3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 := rfl
  have hBridge19 : (q11EdgeS002G007082P00LogP3 * (q11EdgeS002G007082P00LogY ^ 2)) = q11EdgeS002G007082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 3 q11EdgeS002G007082P00LogP3 q11EdgeS002G007082P00LogP4 q11EdgeS002G007082P00LogP3_exact hBridge19
theorem q11EdgeS002G007082P00LogP5_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P00LogP5 := by
  have hBridge1 : q11EdgeS002G007082P00LogP5 = N3.frac (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849) (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601) := rfl
  have hBridge2 : q11EdgeS002G007082P00LogP4 = N3.frac (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321) (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681) := rfl
  have hBridge3 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt4 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge8 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge10 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge9.trans hBridge8
  have hInt11 : (3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2929705839117963318858409972558261425240219046183699882578224226142277633420638647012321 : Int) * (7357088904300218255769 : Int) * (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 : Int) = (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849 : Int) * 3895673994776412203722803101935204402875324509047837682359808733294673873948508717250038936947681 * 1404900773352659662375321 := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogP4 * (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849) (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849 : Int) * 5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 = (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849 : Int) * 5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 := rfl
  have hBridge19 : (q11EdgeS002G007082P00LogP4 * (q11EdgeS002G007082P00LogY ^ 2)) = q11EdgeS002G007082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 4 q11EdgeS002G007082P00LogP4 q11EdgeS002G007082P00LogP5 q11EdgeS002G007082P00LogP4_exact hBridge19
theorem q11EdgeS002G007082P00LogP6_exact : (q11EdgeS002G007082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P00LogP6 := by
  have hBridge1 : q11EdgeS002G007082P00LogP6 = N3.frac (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881) (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921) := rfl
  have hBridge2 : q11EdgeS002G007082P00LogP5 = N3.frac (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849) (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601) := rfl
  have hBridge3 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hInt4 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge8 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge10 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge9.trans hBridge8
  have hInt11 : (5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21554106321838328257188471433214723851404197479024296505655119600881942090000174557262404896078255093672329849 : Int) * (7357088904300218255769 : Int) * (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 : Int) = (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881 : Int) * 5473035407991226542898967108366603149847013739027499275118519802490055159342478067437620119471575838715223356997962580601 * 1404900773352659662375321 := rfl
  have hBridge15 : (q11EdgeS002G007082P00LogP5 * (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881) (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881 : Int) * 7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 = (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881 : Int) * 7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 := rfl
  have hBridge19 : (q11EdgeS002G007082P00LogP5 * (q11EdgeS002G007082P00LogY ^ 2)) = q11EdgeS002G007082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00LogY ^ 2) 5 q11EdgeS002G007082P00LogP5 q11EdgeS002G007082P00LogP6 q11EdgeS002G007082P00LogP5_exact hBridge19
def q11EdgeS002G007082P00LogPositive : QI := ⟨((1683658332205 : Rat) / 1099511627776), ((1683658332207 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P00LogPositive_exact : logPos q11EdgeS002G007082P00LogArgument q11EdgeS002G007082P00LogK = q11EdgeS002G007082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P00LogArgument q11EdgeS002G007082P00LogK q11EdgeS002G007082P00LogDown q11EdgeS002G007082P00LogUp q11EdgeS002G007082P00LogY q11EdgeS002G007082P00LogH0 q11EdgeS002G007082P00LogP6 q11EdgeS002G007082P00LogPositive
    q11EdgeS002G007082P00LogDown_exact q11EdgeS002G007082P00LogUp_exact q11EdgeS002G007082P00LogY_exact q11EdgeS002G007082P00LogH0_exact q11EdgeS002G007082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00LogDown = N3.frac (635529288251) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082P00LogUp = N3.frac (1271058576503) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P00LogY = N3.frac (85773474363) (1185285102139) := rfl
  have hBridge7 : q11EdgeS002G007082P00LogH0 = N3.frac (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332) (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385) := rfl
  have hBridge8 : q11EdgeS002G007082P00LogP6 = N3.frac (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881) (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (635529288251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635529288250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1185285102139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185285102138 rfl
  have hInt15 : (0 : Int) * 1185285102139 ≤ (85773474363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85773474363 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G007082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85773474363 : Int) * (2110808370894388272513829636496435890632935436123535582508345381404461758890096733658232761311792827492324371988011569948332 : Int) * (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) = (181051367686115607873032823888976653006077159473776303387197833805445057609973599519024466956263760338480166099993785738310636036612516 : Int) * 1185285102139 * 2107118632076622219016102336721142212691100289525587220920630123958671236346854055963483745996556697905360992444215593531385 := rfl
  have hBridge21 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0) = N3.frac (181051367686115607873032823888976653006077159473776303387197833805445057609973599519024466956263760338480166099993785738310636036612516) (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (181051367686115607873032823888976653006077159473776303387197833805445057609973599519024466956263760338480166099993785738310636036612516 : Int) * (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) = (362102735372231215746065647777953306012154318947552606774395667610890115219947199038048933912527520676960332199987571476621272073225032 : Int) * 1 * 2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) = N3.frac (362102735372231215746065647777953306012154318947552606774395667610890115219947199038048933912527520676960332199987571476621272073225032) (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9113742108351050542870888827552227881460686598545567534078582827038659128014982043611166891725072257889393520658046436971557096217998017482449686818801903019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85773474363 : Int) * (158575476462503953907472840481009010426164974059071994676719154927341506415552713681647470499779454674877037996657242072085215148881 : Int) * (9113742108351050542870888827552227881460686598545567534078582827038659128014982043611166891725072257889393520658046436971557096217998017482449686818801903019 : Int) = (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * 1185285102139 * 7689071677273363366487239725392668910497371306693799077589473283748168077096093190324103085090511775505141195862961087607262868508228730575747921 := rfl
  have hBridge31 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) = N3.frac (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803) (9113742108351050542870888827552227881460686598545567534078582827038659128014982043611166891725072257889393520658046436971557096217998017482449686818801903019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1185285102139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (85773474363 : Int) * (85773474363 : Int) * (1404900773352659662375321 : Int) = (7357088904300218255769 : Int) * 1185285102139 * 1185285102139 := rfl
  have hBridge36 : (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) = N3.frac (7357088904300218255769) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G007082P00LogY ^ 2) = (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogY) := pow_two q11EdgeS002G007082P00LogY
  have hBridge38 : (q11EdgeS002G007082P00LogY ^ 2) = N3.frac (7357088904300218255769) (1404900773352659662375321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1404900773352659662375321 - (7357088904300218255769 : Int) * 1) * (1404900773352659662375321 : Int) = (1397543684448359444119552 : Int) * 1 * 1404900773352659662375321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2)) = N3.frac (1397543684448359444119552) (1404900773352659662375321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9113742108351050542870888827552227881460686598545567534078582827038659128014982043611166891725072257889393520658046436971557096217998017482449686818801903019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1404900773352659662375321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9066015882973586054197758081205092760917285934588651055247076583135214895106675198788625957301902765533422881718647642690283173540204167143243014336338198528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1397543684448359444119552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * 1404900773352659662375321 * (9066015882973586054197758081205092760917285934588651055247076583135214895106675198788625957301902765533422881718647642690283173540204167143243014336338198528 : Int) = (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * 9113742108351050542870888827552227881460686598545567534078582827038659128014982043611166891725072257889393520658046436971557096217998017482449686818801903019 * (1397543684448359444119552 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))) = N3.frac (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803) (9066015882973586054197758081205092760917285934588651055247076583135214895106675198788625957301902765533422881718647642690283173540204167143243014336338198528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9066015882973586054197758081205092760917285934588651055247076583135214895106675198788625957301902765533422881718647642690283173540204167143243014336338198528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * (4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 : Int) = (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * 1 * 9066015882973586054197758081205092760917285934588651055247076583135214895106675198788625957301902765533422881718647642690283173540204167143243014336338198528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2)))) = N3.frac (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803) (4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G007082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G007082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G007082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G007082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1271058576503 : Int) * 549755813888 - (635529288251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G007082P00LogUp - q11EdgeS002G007082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271058576502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (635529288251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1271058576502 : Int) = (1 : Int) * 1099511627776 * (635529288251 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G007082P00LogUp - q11EdgeS002G007082P00LogDown) / q11EdgeS002G007082P00LogDown) = N3.frac (1) (1271058576502) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((362102735372231215746065647777953306012154318947552606774395667610890115219947199038048933912527520676960332199987571476621272073225032 : Int) * 4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 - (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * 2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515) * (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 : Int) = (23002472315496674204120600185933905711485324361349450476005837167873929260261376561251681201589568751482352215029036238388765228161874458746417434675706632607 : Int) * 2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 * 4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) = N3.frac (23002472315496674204120600185933905711485324361349450476005837167873929260261376561251681201589568751482352215029036238388765228161874458746417434675706632607) (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G007082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23002472315496674204120600185933905711485324361349450476005837167873929260261376561251681201589568751482352215029036238388765228161874458746417434675706632607 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240) * (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 : Int) = (23169077825767090147925953868600991701026614538050899987006494739395632365136618854279196659480540247408945907682089694119485111614863742188274695706987402790468251061735791 : Int) * 158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogK : Rat) * L2.lo)) = N3.frac (23169077825767090147925953868600991701026614538050899987006494739395632365136618854279196659480540247408945907682089694119485111614863742188274695706987402790468251061735791) (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14423207086548886904405524220099011210550227623209217587893076382260569151306074179890995841162118036075900039097848522461814139723052084091522977353265315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((362102735372231215746065647777953306012154318947552606774395667610890115219947199038048933912527520676960332199987571476621272073225032 : Int) * 4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 + (13601569564957092821268755357116614944160661106864371782974842908111351828280210711447868654516631852709686118783656832568286199523883681637803 : Int) * 2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515) * (14423207086548886904405524220099011210550227623209217587893076382260569151306074179890995841162118036075900039097848522461814139723052084091522977353265315840 : Int) = (2091133846863420573999104289311944956760029320399594702025756152172612499933176759625423710576306372935288034478065992401552734921832203525489464230311025347 : Int) * 2497536323039929128540617686266195617930315268726628121002862234088593867388102318954004253927795038019060371284908487038584177427132515 * 4533007941486793027098879040602546380458642967294325527623538291567607447553337599394312978650951382766711440859323821345141586770102083571621507168169099264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) = N3.frac (2091133846863420573999104289311944956760029320399594702025756152172612499933176759625423710576306372935288034478065992401552734921832203525489464230311025347) (14423207086548886904405524220099011210550227623209217587893076382260569151306074179890995841162118036075900039097848522461814139723052084091522977353265315840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14423207086548886904405524220099011210550227623209217587893076382260569151306074179890995841162118036075900039097848522461814139723052084091522977353265315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271058576502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2091133846863420573999104289311944956760029320399594702025756152172612499933176759625423710576306372935288034478065992401552734921832203525489464230311025347 : Int) * 1271058576502 + (1 : Int) * 14423207086548886904405524220099011210550227623209217587893076382260569151306074179890995841162118036075900039097848522461814139723052084091522977353265315840) * (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 : Int) = (23002472315622447687989025284648002328522097052737059863794885026265995378744845528558154610077949991147685577614309228932783932287744742718625218678680675937 : Int) * 14423207086548886904405524220099011210550227623209217587893076382260569151306074179890995841162118036075900039097848522461814139723052084091522977353265315840 * 1271058576502 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogUp - q11EdgeS002G007082P00LogDown) / q11EdgeS002G007082P00LogDown)) = N3.frac (23002472315622447687989025284648002328522097052737059863794885026265995378744845528558154610077949991147685577614309228932783932287744742718625218678680675937) (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G007082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23002472315622447687989025284648002328522097052737059863794885026265995378744845528558154610077949991147685577614309228932783932287744742718625218678680675937 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240) * (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 : Int) = (23169077825779084842081240243133516966618588245653380649774014963595181935736853519932063588517359216336609259798754541239549704451818140483330818971002713953418147445190289 : Int) * 158655277952037755948460766421089123316052503855301393466823840204866260664366815978800954252783298396834900430076333747079955536953572925006752750885918474240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogUp - q11EdgeS002G007082P00LogDown) / q11EdgeS002G007082P00LogDown)) + ((q11EdgeS002G007082P00LogK : Rat) * L2.hi)) = N3.frac (23169077825779084842081240243133516966618588245653380649774014963595181935736853519932063588517359216336609259798754541239549704451818140483330818971002713953418147445190289) (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1683658332205 : Int) * 15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 ≤ (23169077825767090147925953868600991701026614538050899987006494739395632365136618854279196659480540247408945907682089694119485111614863742188274695706987402790468251061735791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11128164470824774236329550474245230754755298910544380302024599916717984218404102185852487069064834634718831717136772167692483249669231840803382897848391382136959830448930816 rfl
  have hInt114 : (23169077825767090147925953868600991701026614538050899987006494739395632365136618854279196659480540247408945907682089694119485111614863742188274695706987402790468251061735791 : Int) * 1099511627776 < ((1683658332205 : Int)+1) * 15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4002381903690545201504308628107781646449049067599444605929028642858647390975362533805501884790994451283031803492761003682787168207352491186549424738232617863040169551069183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogK : Rat) * L2.lo))) = N3.frac (1683658332205) 1099511627776 := root129_rdn_cert (1683658332205 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1683658332207 : Int)-1) * 15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 < (23169077825779084842081240243133516966618588245653380649774014963595181935736853519932063588517359216336609259798754541239549704451818140483330818971002713953418147445190289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9185923791663649776186137198769953840148330787480034166718186373807203208591472372585602477898103030651789309727645176739613067472444732107027557823951536639550400457867263 rfl
  have hInt118 : (23169077825779084842081240243133516966618588245653380649774014963595181935736853519932063588517359216336609259798754541239549704451818140483330818971002713953418147445190289 : Int) * 1099511627776 ≤ (1683658332207 : Int) * 15130546374515319437833859102353012401204347978143824907953628559576631609379464719657988953855829086001863520629533171375270417876584331989932322586624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944622582851669661647721903583058561056017190663790741235442185769428400787992347072386475957726055350074210901887994635657350404139599882904764762672463360449599542132736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogUp - q11EdgeS002G007082P00LogDown) / q11EdgeS002G007082P00LogDown)) + ((q11EdgeS002G007082P00LogK : Rat) * L2.hi))) = N3.frac (1683658332207) 1099511627776 := root129_rup_cert (1683658332207 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G007082P00LogPositive.lo = N3.frac (1683658332205) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G007082P00LogPositive.hi = N3.frac (1683658332207) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1683658332205 : Int) * 1099511627776 = (1683658332205 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogK : Rat) * L2.lo))) = q11EdgeS002G007082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1683658332207 : Int) * 1099511627776 = (1683658332207 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P00LogY * q11EdgeS002G007082P00LogP6) / ((1 : Rat) - (q11EdgeS002G007082P00LogY ^ 2))))) + ((q11EdgeS002G007082P00LogUp - q11EdgeS002G007082P00LogDown) / q11EdgeS002G007082P00LogDown)) + ((q11EdgeS002G007082P00LogK : Rat) * L2.hi))) = q11EdgeS002G007082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G007082P00LogValue : QI := ⟨((1683658332205 : Rat) / 1099511627776), ((1683658332207 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P00LogValue_exact : logI q11EdgeS002G007082P00LogArgument = q11EdgeS002G007082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P00LogArgument q11EdgeS002G007082P00LogK q11EdgeS002G007082P00LogPositive q11EdgeS002G007082P00LogValue q11EdgeS002G007082P00LogK_exact q11EdgeS002G007082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00LogArgument = N3.frac (7290558502120361957361304065943950238918801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (7290558502120361957361304065943950238918801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7290558502120361957361304065943950238918800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P00LogPositive.lo = N3.frac (1683658332205) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082P00LogPositive.hi = N3.frac (1683658332207) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082P00LogValue.lo = N3.frac (1683658332205) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082P00LogValue.hi = N3.frac (1683658332207) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1683658332205 : Int) * 1099511627776 = (1683658332205 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082P00LogPositive.lo = q11EdgeS002G007082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1683658332207 : Int) * 1099511627776 = (1683658332207 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082P00LogPositive.hi = q11EdgeS002G007082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P00AtanMagnitude : Rat := ((2693240103951712720599 : Rat) / 192396061775000000000)
def q11EdgeS002G007082P00AtanReduced : Rat := ((192396061775000000000 : Rat) / 2693240103951712720599)
def q11EdgeS002G007082P00AtanRatio : Rat := ((192396061775000000000 : Rat) / 2693240103951712720599)
def q11EdgeS002G007082P00AtanDown : Rat := ((78545431857 : Rat) / 1099511627776)
def q11EdgeS002G007082P00AtanUp : Rat := ((39272715929 : Rat) / 549755813888)
def q11EdgeS002G007082P00AtanIndex : Nat := 0
theorem q11EdgeS002G007082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P00AtanArgument = q11EdgeS002G007082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P00AtanArgument = N3.frac (2693240103951712720599) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (2693240103951712720599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693240103951712720599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P00AtanMagnitude = N3.frac (2693240103951712720599) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2693240103951712720599 : Int) * 192396061775000000000 = (2693240103951712720599 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082P00AtanArgument = q11EdgeS002G007082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P00AtanMagnitude = q11EdgeS002G007082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P00AtanMagnitude = N3.frac (2693240103951712720599) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (2693240103951712720599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500844042176712720598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (2693240103951712720599 : Int) = (192396061775000000000 : Int) * 1 * (2693240103951712720599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P00AtanMagnitude) = N3.frac (192396061775000000000) (2693240103951712720599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P00AtanReduced = N3.frac (192396061775000000000) (2693240103951712720599) := rfl
  have hInt14 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 2693240103951712720599 = (192396061775000000000 : Int) * 2693240103951712720599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P00AtanMagnitude) = q11EdgeS002G007082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P00AtanIndex_exact : atIdx q11EdgeS002G007082P00AtanReduced = q11EdgeS002G007082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P00AtanReduced = N3.frac (192396061775000000000) (2693240103951712720599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2693240103951712720599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2693240103951712720598 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 2693240103951712720599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154071609751712720598 rfl
  have hBridge13 : q11EdgeS002G007082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P00AtanIndex]
theorem q11EdgeS002G007082P00AtanRatio_exact : (q11EdgeS002G007082P00AtanReduced - (q11EdgeS002G007082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P00AtanReduced * ((q11EdgeS002G007082P00AtanIndex : Rat) / 4)) = q11EdgeS002G007082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P00AtanReduced = N3.frac (192396061775000000000) (2693240103951712720599) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 2693240103951712720599) * (2693240103951712720599 : Int) = (192396061775000000000 : Int) * 2693240103951712720599 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P00AtanReduced - ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (2693240103951712720599) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2693240103951712720599 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P00AtanReduced * ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P00AtanReduced * ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (2693240103951712720599 : Int) = (192396061775000000000 : Int) * 2693240103951712720599 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P00AtanReduced - ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P00AtanReduced * ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (2693240103951712720599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P00AtanRatio = N3.frac (192396061775000000000) (2693240103951712720599) := rfl
  have hInt35 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2693240103951712720599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 2693240103951712720599 = (192396061775000000000 : Int) * 2693240103951712720599 := rfl
  have hBridge38 : ((q11EdgeS002G007082P00AtanReduced - ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P00AtanReduced * ((q11EdgeS002G007082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P00AtanDown_exact : rdn q11EdgeS002G007082P00AtanRatio = q11EdgeS002G007082P00AtanDown := by
  have hBridge1 : q11EdgeS002G007082P00AtanRatio = N3.frac (192396061775000000000) (2693240103951712720599) := rfl
  have hInt2 : 0 < (2693240103951712720599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78545431857 : Int) * 2693240103951712720599 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 443253948151165277657 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((78545431857 : Int)+1) * 2693240103951712720599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249986155800547442941 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P00AtanRatio) = N3.frac (78545431857) 1099511627776 := root129_rdn_cert (78545431857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78545431857 : Int) * 1099511627776 = (78545431857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P00AtanRatio) = q11EdgeS002G007082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P00AtanUp_exact : rup q11EdgeS002G007082P00AtanRatio = q11EdgeS002G007082P00AtanUp := by
  have hBridge1 : q11EdgeS002G007082P00AtanRatio = N3.frac (192396061775000000000) (2693240103951712720599) := rfl
  have hInt2 : 0 < (2693240103951712720599 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78545431858 : Int)-1) * 2693240103951712720599 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443253948151165277656 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (78545431858 : Int) * 2693240103951712720599 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2249986155800547442942 rfl
  have hBridge5 : (rup q11EdgeS002G007082P00AtanRatio) = N3.frac (78545431858) 1099511627776 := root129_rup_cert (78545431858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P00AtanUp = N3.frac (39272715929) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78545431858 : Int) * 549755813888 = (39272715929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P00AtanRatio) = q11EdgeS002G007082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P00AtanH0 : Rat := ((992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G007082P00AtanH1 : Rat := ((819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G007082P00AtanH2 : Rat := ((135553272981602216077627002187024960497691741603224851952368750948352383357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G007082P00AtanH3 : Rat := ((16012974294646400513860066718576144119524589792071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G007082P00AtanH4 : Rat := ((13242659551970497247551895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G007082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P00AtanP1 : Rat := ((6169384865602630468449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082P00AtanP2 : Rat := ((38061309619926786807837404730273061184465601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082P00AtanP3 : Rat := ((234814867534192125786392657802916439545889915275808608932356322849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082P00AtanP4 : Rat := ((1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082P00AtanP5 : Rat := ((8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082P00AtanP6 : Rat := ((55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082P00AtanH6_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 6 0 = q11EdgeS002G007082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P00AtanH5_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 5 1 = q11EdgeS002G007082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6169384865602630468449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH6)) = q11EdgeS002G007082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P00AtanDown ^ 2) 5 0 q11EdgeS002G007082P00AtanH6 q11EdgeS002G007082P00AtanH5 q11EdgeS002G007082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52558b482fbf6352 : q11EdgeS002G007082P00AtanH4 = N3.frac (13242659551970497247551895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanH4_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 4 2 = q11EdgeS002G007082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH4 = N3.frac (13242659551970497247551895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52558b482fbf6352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6169384865602630468449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6169384865602630468449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH5) = N3.frac (-6169384865602630468449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6169384865602630468449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242659551970497247551895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH5)) = N3.frac (13242659551970497247551895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242659551970497247551895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242659551970497247551895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH5)) = q11EdgeS002G007082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P00AtanDown ^ 2) 4 1 q11EdgeS002G007082P00AtanH5 q11EdgeS002G007082P00AtanH4 q11EdgeS002G007082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf93620b0c7e4128 : q11EdgeS002G007082P00AtanH3 = N3.frac (16012974294646400513860066718576144119524589792071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanH3_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 3 3 = q11EdgeS002G007082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH3 = N3.frac (16012974294646400513860066718576144119524589792071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf93620b0c7e4128
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P00AtanH4 = N3.frac (13242659551970497247551895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52558b482fbf6352
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6169384865602630468449 : Int) * (13242659551970497247551895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9077673713361655197209491614709870955809740095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH4) = N3.frac (-9077673713361655197209491614709870955809740095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9077673713361655197209491614709870955809740095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16012974294646400513860066718576144119524589792071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH4)) = N3.frac (16012974294646400513860066718576144119524589792071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16012974294646400513860066718576144119524589792071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16012974294646400513860066718576144119524589792071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH4)) = q11EdgeS002G007082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P00AtanDown ^ 2) 3 2 q11EdgeS002G007082P00AtanH4 q11EdgeS002G007082P00AtanH3 q11EdgeS002G007082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b481249776fadf7d : q11EdgeS002G007082P00AtanH2 = N3.frac (135553272981602216077627002187024960497691741603224851952368750948352383357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanH2_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 2 4 = q11EdgeS002G007082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH2 = N3.frac (135553272981602216077627002187024960497691741603224851952368750948352383357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b481249776fadf7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P00AtanH3 = N3.frac (16012974294646400513860066718576144119524589792071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf93620b0c7e4128
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6169384865602630468449 : Int) * (16012974294646400513860066718576144119524589792071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-98790201266675460057381074035953044204903691239561564598985310235867879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH3) = N3.frac (-98790201266675460057381074035953044204903691239561564598985310235867879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-98790201266675460057381074035953044204903691239561564598985310235867879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135553272981602216077627002187024960497691741603224851952368750948352383357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH3)) = N3.frac (135553272981602216077627002187024960497691741603224851952368750948352383357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135553272981602216077627002187024960497691741603224851952368750948352383357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135553272981602216077627002187024960497691741603224851952368750948352383357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH3)) = q11EdgeS002G007082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P00AtanDown ^ 2) 2 3 q11EdgeS002G007082P00AtanH3 q11EdgeS002G007082P00AtanH2 q11EdgeS002G007082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_82bea3644fbfa92c : q11EdgeS002G007082P00AtanH1 = N3.frac (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanH1_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 1 5 = q11EdgeS002G007082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH1 = N3.frac (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82bea3644fbfa92c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P00AtanH2 = N3.frac (135553272981602216077627002187024960497691741603224851952368750948352383357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b481249776fadf7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6169384865602630468449 : Int) * (135553272981602216077627002187024960497691741603224851952368750948352383357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-836280310815598667716469810841390570347940697536805931252359527820854243188548301592154541203293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH2) = N3.frac (-836280310815598667716469810841390570347940697536805931252359527820854243188548301592154541203293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-836280310815598667716469810841390570347940697536805931252359527820854243188548301592154541203293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH2)) = N3.frac (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH2)) = q11EdgeS002G007082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P00AtanDown ^ 2) 1 4 q11EdgeS002G007082P00AtanH2 q11EdgeS002G007082P00AtanH1 q11EdgeS002G007082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b841dc6cca141311 : q11EdgeS002G007082P00AtanH0 = N3.frac (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanH0_exact : hsum (-q11EdgeS002G007082P00AtanDown ^ 2) 0 6 = q11EdgeS002G007082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge8 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (-6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P00AtanH0 = N3.frac (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b841dc6cca141311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P00AtanH1 = N3.frac (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82bea3644fbfa92c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6169384865602630468449 : Int) * (819846167897103585718933947442753392410997419014700898635853940428092031695980966854063939846971881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1685982180115568006429190092793369008088042852967460744235365196330076175453202966299253966746677077537120095673720227523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH1) = N3.frac (-1685982180115568006429190092793369008088042852967460744235365196330076175453202966299253966746677077537120095673720227523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1685982180115568006429190092793369008088042852967460744235365196330076175453202966299253966746677077537120095673720227523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH1)) = N3.frac (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P00AtanDown ^ 2)) * q11EdgeS002G007082P00AtanH1)) = q11EdgeS002G007082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P00AtanDown ^ 2) 0 5 q11EdgeS002G007082P00AtanH1 q11EdgeS002G007082P00AtanH0 q11EdgeS002G007082P00AtanH1_exact hBridge33
theorem q11EdgeS002G007082P00AtanP0_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac9c486a560898d9 : q11EdgeS002G007082P00AtanP1 = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanP1_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP1 = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac9c486a560898d9
  have hBridge2 : q11EdgeS002G007082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge10 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6169384865602630468449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00AtanP0 * (q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6169384865602630468449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6169384865602630468449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P00AtanP0 * (q11EdgeS002G007082P00AtanDown ^ 2)) = q11EdgeS002G007082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00AtanDown ^ 2) 0 q11EdgeS002G007082P00AtanP0 q11EdgeS002G007082P00AtanP1 q11EdgeS002G007082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_860bd6e80b0c44c6 : q11EdgeS002G007082P00AtanP2 = N3.frac (38061309619926786807837404730273061184465601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanP2_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP2 = N3.frac (38061309619926786807837404730273061184465601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_860bd6e80b0c44c6
  have hBridge2 : q11EdgeS002G007082P00AtanP1 = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac9c486a560898d9
  have hBridge3 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge10 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6169384865602630468449 : Int) * (6169384865602630468449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (38061309619926786807837404730273061184465601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00AtanP1 * (q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (38061309619926786807837404730273061184465601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38061309619926786807837404730273061184465601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (38061309619926786807837404730273061184465601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P00AtanP1 * (q11EdgeS002G007082P00AtanDown ^ 2)) = q11EdgeS002G007082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00AtanDown ^ 2) 1 q11EdgeS002G007082P00AtanP1 q11EdgeS002G007082P00AtanP2 q11EdgeS002G007082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da9c6a01abeb847b : q11EdgeS002G007082P00AtanP3 = N3.frac (234814867534192125786392657802916439545889915275808608932356322849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanP3_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP3 = N3.frac (234814867534192125786392657802916439545889915275808608932356322849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da9c6a01abeb847b
  have hBridge2 : q11EdgeS002G007082P00AtanP2 = N3.frac (38061309619926786807837404730273061184465601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_860bd6e80b0c44c6
  have hBridge3 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge10 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38061309619926786807837404730273061184465601 : Int) * (6169384865602630468449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (234814867534192125786392657802916439545889915275808608932356322849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00AtanP2 * (q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (234814867534192125786392657802916439545889915275808608932356322849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234814867534192125786392657802916439545889915275808608932356322849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (234814867534192125786392657802916439545889915275808608932356322849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P00AtanP2 * (q11EdgeS002G007082P00AtanDown ^ 2)) = q11EdgeS002G007082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00AtanDown ^ 2) 2 q11EdgeS002G007082P00AtanP2 q11EdgeS002G007082P00AtanP3 q11EdgeS002G007082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f08bc01df3b3505f : q11EdgeS002G007082P00AtanP4 = N3.frac (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanP4_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP4 = N3.frac (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f08bc01df3b3505f
  have hBridge2 : q11EdgeS002G007082P00AtanP3 = N3.frac (234814867534192125786392657802916439545889915275808608932356322849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da9c6a01abeb847b
  have hBridge3 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge10 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234814867534192125786392657802916439545889915275808608932356322849 : Int) * (6169384865602630468449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00AtanP3 * (q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P00AtanP3 * (q11EdgeS002G007082P00AtanDown ^ 2)) = q11EdgeS002G007082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00AtanDown ^ 2) 3 q11EdgeS002G007082P00AtanP3 q11EdgeS002G007082P00AtanP4 q11EdgeS002G007082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38ede4de44fee23e : q11EdgeS002G007082P00AtanP5 = N3.frac (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanP5_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP5 = N3.frac (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38ede4de44fee23e
  have hBridge2 : q11EdgeS002G007082P00AtanP4 = N3.frac (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f08bc01df3b3505f
  have hBridge3 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge10 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448663289983931364449667168283857774875726405340648761059228370009847216976879952291201 : Int) * (6169384865602630468449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00AtanP4 * (q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P00AtanP4 * (q11EdgeS002G007082P00AtanDown ^ 2)) = q11EdgeS002G007082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00AtanDown ^ 2) 4 q11EdgeS002G007082P00AtanP4 q11EdgeS002G007082P00AtanP5 q11EdgeS002G007082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b9bfca673acd48d : q11EdgeS002G007082P00AtanP6 = N3.frac (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanP6_exact : (q11EdgeS002G007082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P00AtanP6 = N3.frac (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b9bfca673acd48d
  have hBridge2 : q11EdgeS002G007082P00AtanP5 = N3.frac (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38ede4de44fee23e
  have hBridge3 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78545431857 : Int) * (78545431857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6169384865602630468449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P00AtanDown ^ 2) = (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanDown) := pow_two q11EdgeS002G007082P00AtanDown
  have hBridge10 : (q11EdgeS002G007082P00AtanDown ^ 2) = N3.frac (6169384865602630468449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8937361376580980890102461770138806850835920267267703422169398892816065583433039163696953633324548229490817249 : Int) * (6169384865602630468449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P00AtanP5 * (q11EdgeS002G007082P00AtanDown ^ 2)) = N3.frac (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P00AtanP5 * (q11EdgeS002G007082P00AtanDown ^ 2)) = q11EdgeS002G007082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P00AtanDown ^ 2) 5 q11EdgeS002G007082P00AtanP5 q11EdgeS002G007082P00AtanP6 q11EdgeS002G007082P00AtanP5_exact hBridge19
def q11EdgeS002G007082P00AtanSeries : QI := ⟨((1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Rat) / (5005 * 2 ^ 520)), ((1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G007082P00AtanShifted : QI := ⟨((1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Rat) / (5005 * 2 ^ 520)), ((1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G007082P00AtanPositive : QI := ⟨((491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923 : Rat) / (95462799072265625 * 2 ^ 520)), ((491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G007082P00AtanValue : QI := ⟨((51521768675 : Rat) / 34359738368), ((824348298801 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_23df5859dd0f10c8 : q11EdgeS002G007082P00AtanSeries.lo = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd69737998d76afd : q11EdgeS002G007082P00AtanSeries.hi = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanSeries_exact : atser q11EdgeS002G007082P00AtanRatio = q11EdgeS002G007082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P00AtanRatio q11EdgeS002G007082P00AtanDown q11EdgeS002G007082P00AtanUp q11EdgeS002G007082P00AtanH0 q11EdgeS002G007082P00AtanP6 q11EdgeS002G007082P00AtanSeries
    q11EdgeS002G007082P00AtanDown_exact q11EdgeS002G007082P00AtanUp_exact q11EdgeS002G007082P00AtanH0_exact q11EdgeS002G007082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00AtanDown = N3.frac (78545431857) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P00AtanUp = N3.frac (39272715929) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G007082P00AtanH0 = N3.frac (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b841dc6cca141311
  have hBridge7 : q11EdgeS002G007082P00AtanP6 = N3.frac (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b9bfca673acd48d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78545431857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78545431857 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (78545431857 : Int) * (992480220883344239011099691128366202608848687386283591695568487071819258301030656966114207046106388025285601113834064722237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (77954787558813023271519851856156835006755180200323233288001485690176165017903885059599865807619538557812470975249936830645793916104109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanH0) = N3.frac (77954787558813023271519851856156835006755180200323233288001485690176165017903885059599865807619538557812470975249936830645793916104109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78545431857 : Int) * (55138022015100195223319351955721827458852302027501305493940144390077537505889674100801602076881685842707799669250881140508719476801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) = N3.frac (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) / (13 : Rat)) = N3.frac (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((77954787558813023271519851856156835006755180200323233288001485690176165017903885059599865807619538557812470975249936830645793916104109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanH0) - ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) / (13 : Rat))) = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((77954787558813023271519851856156835006755180200323233288001485690176165017903885059599865807619538557812470975249936830645793916104109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4330839750916818208940627056387548479916794960328686730652815337627576049115219133244449985006140130409687099283552222859034067979401637849457 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1225140220751491977758041479262872184835909594883738492520778297085602827526912771349682566660660714261564442998073621753702817459185025838406128772901688644337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanH0) + ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) / (13 : Rat))) = N3.frac (1225140220751491977758041479262872184835909594883738492520778297085602827526912771349682566660660714261564442998073621753702817459185025838406128772901688644337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39272715929 : Int) * 1099511627776 - (78545431857 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G007082P00AtanUp - q11EdgeS002G007082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1225140220751491977758041479262872184835909594883738492520778297085602827526912771349682566660660714261564442998073621753702817459185025838406128772901688644337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanH0) + ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P00AtanUp - q11EdgeS002G007082P00AtanDown)) = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P00AtanSeries.lo = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23df5859dd0f10c8
  have hBridge52 : q11EdgeS002G007082P00AtanSeries.hi = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd69737998d76afd
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanH0) - ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) / (13 : Rat))) = q11EdgeS002G007082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanH0) + ((q11EdgeS002G007082P00AtanDown * q11EdgeS002G007082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P00AtanUp - q11EdgeS002G007082P00AtanDown)) = q11EdgeS002G007082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf2801ba68223a8a : q11EdgeS002G007082P00AtanShifted.lo = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e7614ca3188e13c : q11EdgeS002G007082P00AtanShifted.hi = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanShifted_exact : atanS q11EdgeS002G007082P00AtanReduced = q11EdgeS002G007082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P00AtanReduced q11EdgeS002G007082P00AtanRatio q11EdgeS002G007082P00AtanIndex q11EdgeS002G007082P00AtanSeries q11EdgeS002G007082P00AtanShifted
    q11EdgeS002G007082P00AtanIndex_exact q11EdgeS002G007082P00AtanRatio_exact q11EdgeS002G007082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00AtanSeries.lo = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23df5859dd0f10c8
  have hBridge5 : q11EdgeS002G007082P00AtanSeries.hi = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd69737998d76afd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P00AtanSeries.lo) = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P00AtanSeries.hi) = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P00AtanShifted.lo = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2801ba68223a8a
  have hBridge17 : q11EdgeS002G007082P00AtanShifted.hi = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7614ca3188e13c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P00AtanSeries.lo) = q11EdgeS002G007082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P00AtanSeries.hi) = q11EdgeS002G007082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26d549740d9aca5b : q11EdgeS002G007082P00AtanPositive.lo = N3.frac (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcd193486c05d775 : q11EdgeS002G007082P00AtanPositive.hi = N3.frac (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P00AtanPositive_exact : atanP q11EdgeS002G007082P00AtanMagnitude = q11EdgeS002G007082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P00AtanMagnitude q11EdgeS002G007082P00AtanReduced q11EdgeS002G007082P00AtanShifted q11EdgeS002G007082P00AtanPositive
    q11EdgeS002G007082P00AtanReduced_exact q11EdgeS002G007082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00AtanMagnitude = N3.frac (2693240103951712720599) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (2693240103951712720599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500844042176712720598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P00AtanShifted.lo = N3.frac (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2801ba68223a8a
  have hBridge24 : q11EdgeS002G007082P00AtanShifted.hi = N3.frac (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7614ca3188e13c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1225140220767116329252373020380937078971024392244010226224816477695652908109837756902475493589362846307397220313728555543965457606776742956680966640859670975217 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P00AtanShifted.hi) = N3.frac (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1225140220751488643011433273312851300553076176471408956588658843996820224859102798116124747941928116035075988270173206294636369123973424382173784633640544562447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P00AtanShifted.lo) = N3.frac (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P00AtanPositive.lo = N3.frac (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26d549740d9aca5b
  have hBridge46 : q11EdgeS002G007082P00AtanPositive.hi = N3.frac (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd193486c05d775
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P00AtanShifted.hi) = q11EdgeS002G007082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P00AtanShifted.lo) = q11EdgeS002G007082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P00AtanValue_exact : atanI q11EdgeS002G007082P00AtanArgument = q11EdgeS002G007082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P00AtanArgument q11EdgeS002G007082P00AtanMagnitude q11EdgeS002G007082P00AtanPositive q11EdgeS002G007082P00AtanValue
    q11EdgeS002G007082P00AtanMagnitude_exact q11EdgeS002G007082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00AtanArgument = N3.frac (2693240103951712720599) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (2693240103951712720599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693240103951712720599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P00AtanPositive.lo = N3.frac (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26d549740d9aca5b
  have hBridge10 : q11EdgeS002G007082P00AtanPositive.hi = N3.frac (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd193486c05d775
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1648696597600 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46383353209653388694541882509943039700622620600832812271361287271051769128956360568539029146275760554312362270382669058963514688663547251776810287623469048901416527748661248 rfl
  have hInt13 : (491329482048284516493822730034504883687746577565550796058684548506142904234303871554766626272941812256618841832800316415039308293317264408802167570950708172957177547731499923 : Int) * 1099511627776 < ((1648696597600 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281283046640750412493778406142499635436263248208077973155916178675371223891151562375276307095547245576491394810786094049059132691579580592861375324073068551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P00AtanPositive.lo) = N3.frac (1648696597600) 1099511627776 := root129_rdn_cert (1648696597600 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1648696597602 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46453289716207395274619689342409349080626866283421291279914834664624510269758594285677830780786809365568382281332204267482085267401866743794596219340251327319828135344603135 rfl
  have hInt17 : (491329482048582590955317853474111932341857662494465957234741247169699495119195060802268187528009597550665334591500340054117114929728725720346522408026238814865343146200138861 : Int) * 1099511627776 ≤ (1648696597602 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281213110134196405913700599310033326056259002525489494147362631281798482750349328658137505461036196765235374799836558840540562112841261100843589392356286272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G007082P00AtanPositive.hi) = N3.frac (1648696597602) 1099511627776 := root129_rup_cert (1648696597602 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P00AtanValue.lo = N3.frac (51521768675) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G007082P00AtanValue.hi = N3.frac (824348298801) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648696597600 : Int) * 34359738368 = (51521768675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P00AtanPositive.lo) = q11EdgeS002G007082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648696597602 : Int) * 549755813888 = (824348298801 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P00AtanPositive.hi) = q11EdgeS002G007082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P00 : EV := ⟨⟨((-300082772015 : Rat) / 1099511627776), ((-75020693003 : Rat) / 274877906944)⟩, ⟨((1683658332205 : Rat) / 2199023255552), ((1683658332207 : Rat) / 2199023255552)⟩, ⟨((51521768675 : Rat) / 34359738368), ((824348298801 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G007082P00AtU_exact : edge q11EdgeS002G007082P00U q11EdgeS002G007082Y = q11EdgeS002G007082P00 := by
  refine q11Edge082_exact q11EdgeS002G007082P00U q11EdgeS002G007082Y q11EdgeS002G007082P00LogArgument q11EdgeS002G007082P00AtanArgument q11EdgeS002G007082P00LogValue q11EdgeS002G007082P00AtanValue q11EdgeS002G007082P00
    q11EdgeS002G007082P00LogArgument_exact q11EdgeS002G007082P00AtanArgument_exact q11EdgeS002G007082P00LogValue_exact q11EdgeS002G007082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P00U = N3.frac (2693240103951712720599) (1255646916662387005000) := rfl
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
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (2693240103951712720599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693240103951712720599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P00LogValue.lo = N3.frac (1683658332205) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082P00LogValue.hi = N3.frac (1683658332207) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1683658332205 : Int) * (2199023255552 : Int) = (1683658332205 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) = N3.frac (1683658332205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1683658332207 : Int) * (2199023255552 : Int) = (1683658332207 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) = N3.frac (1683658332207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P00AtanValue.lo = N3.frac (51521768675) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G007082P00AtanValue.hi = N3.frac (824348298801) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1683658332205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515364923347 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) - (1 : Rat)) = N3.frac (-515364923347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2693240103951712720599 : Int) * (-515364923347 : Int) * (2761196770502753105802438901760000 : Int) = (-1388001479728140738040868462924853 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1388001479728140738040868462924853) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134824061059704741494259712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (51521768675 : Int) * (134824061059704741494259712 : Int) = (30976829339851749681640625 : Int) * 251129383332477401 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.lo) = N3.frac (30976829339851749681640625) (134824061059704741494259712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134824061059704741494259712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1388001479728140738040868462924853 : Int) * 134824061059704741494259712 + (30976829339851749681640625 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (-753596014847976904560868462924853 : Int) * 2761196770502753105802438901760000 * 134824061059704741494259712 := rfl
  have hBridge57 : ((q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.lo)) = N3.frac (-753596014847976904560868462924853) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1683658332207 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-515364923345 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) - (1 : Rat)) = N3.frac (-515364923345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2693240103951712720599 : Int) * (-515364923345 : Int) * (552239354100550621160487780352000 : Int) = (-277600295944550851566593007496731 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) - (1 : Rat))) = N3.frac (-277600295944550851566593007496731) (552239354100550621160487780352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (824348298801 : Int) * (2157184976955275863908155392 : Int) = (495629269438229232599296875 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.hi) = N3.frac (495629269438229232599296875) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552239354100550621160487780352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-277600295944550851566593007496731 : Int) * 2157184976955275863908155392 + (495629269438229232599296875 : Int) * 552239354100550621160487780352000) * (552239354100550621160487780352000 : Int) = (-150719202968364168021173007496731 : Int) * 552239354100550621160487780352000 * 2157184976955275863908155392 := rfl
  have hBridge77 : ((q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.hi)) = N3.frac (-150719202968364168021173007496731) (552239354100550621160487780352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-300082772015 : Int) * 2761196770502753105802438901760000 ≤ (-753596014847976904560868462924853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326185664172164445084834250883072 rfl
  have hInt80 : (-753596014847976904560868462924853 : Int) * 1099511627776 < ((-300082772015 : Int)+1) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2435011106330588660717604650876927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.lo))) = N3.frac (-300082772015) 1099511627776 := root129_rdn_cert (-300082772015 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552239354100550621160487780352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-300082772012 : Int)-1) * 552239354100550621160487780352000 < (-150719202968364168021173007496731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314491314556289769597484079775743 rfl
  have hInt84 : (-150719202968364168021173007496731 : Int) * 1099511627776 ≤ (-300082772012 : Int) * 552239354100550621160487780352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237748039544260851563003700576256 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.hi))) = N3.frac (-300082772012) 1099511627776 := root129_rup_cert (-300082772012 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P00.g.lo = N3.frac (-300082772015) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-300082772015 : Int) * 1099511627776 = (-300082772015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.lo))) = q11EdgeS002G007082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P00.g.hi = N3.frac (-75020693003) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-300082772012 : Int) * 274877906944 = (-75020693003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P00AtanValue.hi))) = q11EdgeS002G007082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P00.l.lo = N3.frac (1683658332205) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1683658332205 : Int) * 2199023255552 = (1683658332205 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.lo) = q11EdgeS002G007082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P00.l.hi = N3.frac (1683658332207) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1683658332207 : Int) * 2199023255552 = (1683658332207 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P00LogValue.hi) = q11EdgeS002G007082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P00.a.lo = N3.frac (51521768675) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (51521768675 : Int) * 34359738368 = (51521768675 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G007082P00AtanValue.lo = q11EdgeS002G007082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P00.a.hi = N3.frac (824348298801) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824348298801 : Int) * 549755813888 = (824348298801 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G007082P00AtanValue.hi = q11EdgeS002G007082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P00_exact : edge (q11EdgeS002G007082X - pinnedEdge 0) q11EdgeS002G007082Y = q11EdgeS002G007082P00 := by
  rw [q11EdgeS002G007082P00U_exact]
  exact q11EdgeS002G007082P00AtU_exact

end Li2Lean.P0.Q11Data
end
