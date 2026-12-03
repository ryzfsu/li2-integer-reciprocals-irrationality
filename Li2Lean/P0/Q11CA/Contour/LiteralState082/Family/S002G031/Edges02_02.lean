/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P02U : Rat := ((15212971464998888869 : Rat) / 8058795039989405000)
def q11EdgeS002G031082P02LogArgument : Rat := ((233901117348537949100606247404612099161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082P02AtanArgument : Rat := ((15212971464998888869 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082P02U_exact : q11EdgeS002G031082X - pinnedEdge 2 = q11EdgeS002G031082P02U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (16 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (15212971464998888869 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 2) = N3.frac (15212971464998888869) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P02U = N3.frac (15212971464998888869) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15212971464998888869 : Int) * 8058795039989405000 = (15212971464998888869 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 2) = q11EdgeS002G031082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P02LogArgument_exact : q11EdgeS002G031082P02U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P02LogArgument := by
  have hBridge1 : q11EdgeS002G031082P02U = N3.frac (15212971464998888869) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15212971464998888869 : Int) * (15212971464998888869 : Int) * (64944177496557835733102512254025000000 : Int) = (231434500794870439016606247404612099161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082P02U * q11EdgeS002G031082P02U) = N3.frac (231434500794870439016606247404612099161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02U ^ 2) = (q11EdgeS002G031082P02U * q11EdgeS002G031082P02U) := pow_two q11EdgeS002G031082P02U
  have hBridge8 : (q11EdgeS002G031082P02U ^ 2) = N3.frac (231434500794870439016606247404612099161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231434500794870439016606247404612099161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (233901117348537949100606247404612099161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P02U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (233901117348537949100606247404612099161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P02LogArgument = N3.frac (233901117348537949100606247404612099161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233901117348537949100606247404612099161 : Int) * 64944177496557835733102512254025000000 = (233901117348537949100606247404612099161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P02U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P02AtanArgument_exact : q11EdgeS002G031082P02U / q11EdgeS002G031082Y = q11EdgeS002G031082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P02U = N3.frac (15212971464998888869) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15212971464998888869 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (15212971464998888869 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P02U / q11EdgeS002G031082Y) = N3.frac (15212971464998888869) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P02AtanArgument = N3.frac (15212971464998888869) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15212971464998888869 : Int) * 1570546578000000000 = (15212971464998888869 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P02U / q11EdgeS002G031082Y) = q11EdgeS002G031082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P02LogK : Int := 2
def q11EdgeS002G031082P02LogDown : Rat := ((494996257147 : Rat) / 549755813888)
def q11EdgeS002G031082P02LogUp : Rat := ((989992514295 : Rat) / 1099511627776)
def q11EdgeS002G031082P02LogY : Rat := ((-54759556741 : Rat) / 1044752071035)
theorem q11EdgeS002G031082P02LogK_exact : logRed q11EdgeS002G031082P02LogArgument = q11EdgeS002G031082P02LogK := by
  have hBridge1 : q11EdgeS002G031082P02LogArgument = N3.frac (233901117348537949100606247404612099161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26459711774162124037513672613718070441 : Int) * 233901117348537949100606247404612099161 + (-95296551396386729372341815093734685819 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P02LogArgument.num = (233901117348537949100606247404612099161 : Int) ∧ q11EdgeS002G031082P02LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (26459711774162124037513672613718070441) (-95296551396386729372341815093734685819) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 233901117348537949100606247404612099161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (233901117348537949100606247404612099161 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 233901117348537949100606247404612099161 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233901117348537949100606247404612099161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (233901117348537949100606247404612099161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P02LogArgument / pow2z (2 : Int)) = N3.frac (233901117348537949100606247404612099161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259776709986231342932410049016100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259776709986231342932410049016099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (233901117348537949100606247404612099161 : Int) * 3 ≤ (4 : Int) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337403487899311524427821453850563702517 rfl
  have hBridge42 : (q11EdgeS002G031082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (259776709986231342932410049016100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259776709986231342932410049016099999999 rfl
  have hInt45 : (2 : Int) * 259776709986231342932410049016100000000 ≤ (233901117348537949100606247404612099161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182149932073151161436998644181636297483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 233901117348537949100606247404612099161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G031082P02LogDown_exact : rdn (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK) = q11EdgeS002G031082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogArgument = N3.frac (233901117348537949100606247404612099161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233901117348537949100606247404612099161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (233901117348537949100606247404612099161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK) = N3.frac (233901117348537949100606247404612099161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259776709986231342932410049016100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989992514294 : Int) * 259776709986231342932410049016100000000 ≤ (233901117348537949100606247404612099161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223728238111438945839404552242033895936 rfl
  have hInt18 : (233901117348537949100606247404612099161 : Int) * 1099511627776 < ((989992514294 : Int)+1) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36048471874792397093005496774066104063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK)) = N3.frac (989992514294) 1099511627776 := root129_rdn_cert (989992514294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P02LogDown = N3.frac (494996257147) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989992514294 : Int) * 549755813888 = (494996257147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK)) = q11EdgeS002G031082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P02LogUp_exact : rup (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK) = q11EdgeS002G031082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogArgument = N3.frac (233901117348537949100606247404612099161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (259776709986231342932410049016100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233901117348537949100606247404612099161 : Int) * 1 * (259776709986231342932410049016100000000 : Int) = (233901117348537949100606247404612099161 : Int) * 64944177496557835733102512254025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK) = N3.frac (233901117348537949100606247404612099161) (259776709986231342932410049016100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259776709986231342932410049016100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989992514295 : Int)-1) * 259776709986231342932410049016100000000 < (233901117348537949100606247404612099161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223728238111438945839404552242033895935 rfl
  have hInt18 : (233901117348537949100606247404612099161 : Int) * 1099511627776 ≤ (989992514295 : Int) * 259776709986231342932410049016100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36048471874792397093005496774066104064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK)) = N3.frac (989992514295) 1099511627776 := root129_rup_cert (989992514295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P02LogUp = N3.frac (989992514295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989992514295 : Int) * 1099511627776 = (989992514295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P02LogArgument / pow2z q11EdgeS002G031082P02LogK)) = q11EdgeS002G031082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P02LogY_exact : logCoordinate q11EdgeS002G031082P02LogDown = q11EdgeS002G031082P02LogY := by
  have hBridge1 : q11EdgeS002G031082P02LogDown = N3.frac (494996257147) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((494996257147 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-54759556741 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P02LogDown - (1 : Rat)) = N3.frac (-54759556741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((494996257147 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1044752071035 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P02LogDown + (1 : Rat)) = N3.frac (1044752071035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54759556741 : Int) * 549755813888 * (1044752071035 : Int) = (-54759556741 : Int) * 549755813888 * (1044752071035 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P02LogDown - (1 : Rat)) / (q11EdgeS002G031082P02LogDown + (1 : Rat))) = N3.frac (-54759556741) (1044752071035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P02LogDown = ((q11EdgeS002G031082P02LogDown - (1 : Rat)) / (q11EdgeS002G031082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P02LogDown = N3.frac (-54759556741) (1044752071035) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt23 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54759556741 : Int) * 1044752071035 = (-54759556741 : Int) * 1044752071035 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P02LogDown = q11EdgeS002G031082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P02LogH0 : Rat := ((39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244 : Rat) / 39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375)
def q11EdgeS002G031082P02LogH1 : Rat := ((12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949 : Rat) / 36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375)
def q11EdgeS002G031082P02LogH2 : Rat := ((6688552076698693120506682878100486159935684200537741987644728470125945504 : Rat) / 33377124202255995807415814418870099496311075502083238333426768945321734375)
def q11EdgeS002G031082P02LogH3 : Rat := ((4377775164762411493328738743753457601805857676909 : Rat) / 30578940463067309193923388893251846242935885349375)
def q11EdgeS002G031082P02LogH4 : Rat := ((445687528545976878983452 : Rat) / 4002191929750379515227825)
def q11EdgeS002G031082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P02LogP1 : Rat := ((2998609054470798541081 : Rat) / 1091506889931921685971225)
def q11EdgeS002G031082P02LogP2 : Rat := ((8991656261554256452012606361031998044648561 : Rat) / 1191387290768856202360651515321500502971528000625)
def q11EdgeS002G031082P02LogP3 : Rat := ((26962461880585644159084500443461808481387676311650281218166034441 : Rat) / 1300407436451532304185031730605328551804327616964282012990653335532015625)
def q11EdgeS002G031082P02LogP4 : Rat := ((80849882325947867115184796288801185896884593630315009092336435631054373303249999370721 : Rat) / 1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625)
def q11EdgeS002G031082P02LogP5 : Rat := ((242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401 : Rat) / 1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625)
def q11EdgeS002G031082P02LogP6 : Rat := ((726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481 : Rat) / 1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625)
theorem q11EdgeS002G031082P02LogH6_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 6 0 = q11EdgeS002G031082P02LogH6 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P02LogH5_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 5 1 = q11EdgeS002G031082P02LogH5 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2998609054470798541081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1091506889931921685971225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH6)) = q11EdgeS002G031082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 5 0 q11EdgeS002G031082P02LogH6 q11EdgeS002G031082P02LogH5 q11EdgeS002G031082P02LogH6_exact hBridge32
theorem q11EdgeS002G031082P02LogH4_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 4 2 = q11EdgeS002G031082P02LogH4 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH4 = N3.frac (445687528545976878983452) (4002191929750379515227825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12006575789251138545683475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2998609054470798541081 : Int) * (1 : Int) * (12006575789251138545683475 : Int) = (2998609054470798541081 : Int) * 1091506889931921685971225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH5) = N3.frac (2998609054470798541081) (12006575789251138545683475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12006575789251138545683475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4002191929750379515227825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12006575789251138545683475 + (2998609054470798541081 : Int) * 9) * (4002191929750379515227825 : Int) = (445687528545976878983452 : Int) * 9 * 12006575789251138545683475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH5)) = N3.frac (445687528545976878983452) (4002191929750379515227825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4002191929750379515227825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4002191929750379515227825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (445687528545976878983452 : Int) * 4002191929750379515227825 = (445687528545976878983452 : Int) * 4002191929750379515227825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH5)) = q11EdgeS002G031082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 4 1 q11EdgeS002G031082P02LogH5 q11EdgeS002G031082P02LogH4 q11EdgeS002G031082P02LogH5_exact hBridge32
theorem q11EdgeS002G031082P02LogH3_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 3 3 = q11EdgeS002G031082P02LogH3 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH3 = N3.frac (4377775164762411493328738743753457601805857676909) (30578940463067309193923388893251846242935885349375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P02LogH4 = N3.frac (445687528545976878983452) (4002191929750379515227825) := rfl
  have hInt19 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4002191929750379515227825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4368420066152472741989055556178835177562269335625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2998609054470798541081 : Int) * (445687528545976878983452 : Int) * (4368420066152472741989055556178835177562269335625 : Int) = (1336442658562678762811883939231774891941191612 : Int) * 1091506889931921685971225 * 4002191929750379515227825 := rfl
  have hBridge23 : ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH4) = N3.frac (1336442658562678762811883939231774891941191612) (4368420066152472741989055556178835177562269335625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4368420066152472741989055556178835177562269335625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30578940463067309193923388893251846242935885349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4368420066152472741989055556178835177562269335625 + (1336442658562678762811883939231774891941191612 : Int) * 7) * (30578940463067309193923388893251846242935885349375 : Int) = (4377775164762411493328738743753457601805857676909 : Int) * 7 * 4368420066152472741989055556178835177562269335625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH4)) = N3.frac (4377775164762411493328738743753457601805857676909) (30578940463067309193923388893251846242935885349375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30578940463067309193923388893251846242935885349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30578940463067309193923388893251846242935885349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4377775164762411493328738743753457601805857676909 : Int) * 30578940463067309193923388893251846242935885349375 = (4377775164762411493328738743753457601805857676909 : Int) * 30578940463067309193923388893251846242935885349375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH4)) = q11EdgeS002G031082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 3 2 q11EdgeS002G031082P02LogH4 q11EdgeS002G031082P02LogH3 q11EdgeS002G031082P02LogH4_exact hBridge32
theorem q11EdgeS002G031082P02LogH2_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 2 4 = q11EdgeS002G031082P02LogH2 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH2 = N3.frac (6688552076698693120506682878100486159935684200537741987644728470125945504) (33377124202255995807415814418870099496311075502083238333426768945321734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P02LogH3 = N3.frac (4377775164762411493328738743753457601805857676909) (30578940463067309193923388893251846242935885349375) := rfl
  have hInt19 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30578940463067309193923388893251846242935885349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2998609054470798541081 : Int) * (4377775164762411493328738743753457601805857676909 : Int) * (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) = (13127236247493959023519994326466260673469100121094320959374681061598629 : Int) * 1091506889931921685971225 * 30578940463067309193923388893251846242935885349375 := rfl
  have hBridge23 : ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH3) = N3.frac (13127236247493959023519994326466260673469100121094320959374681061598629) (33377124202255995807415814418870099496311075502083238333426768945321734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33377124202255995807415814418870099496311075502083238333426768945321734375 + (13127236247493959023519994326466260673469100121094320959374681061598629 : Int) * 5) * (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) = (6688552076698693120506682878100486159935684200537741987644728470125945504 : Int) * 5 * 33377124202255995807415814418870099496311075502083238333426768945321734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH3)) = N3.frac (6688552076698693120506682878100486159935684200537741987644728470125945504) (33377124202255995807415814418870099496311075502083238333426768945321734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6688552076698693120506682878100486159935684200537741987644728470125945504 : Int) * 33377124202255995807415814418870099496311075502083238333426768945321734375 = (6688552076698693120506682878100486159935684200537741987644728470125945504 : Int) * 33377124202255995807415814418870099496311075502083238333426768945321734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH3)) = q11EdgeS002G031082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 2 3 q11EdgeS002G031082P02LogH3 q11EdgeS002G031082P02LogH2 q11EdgeS002G031082P02LogH3_exact hBridge32
theorem q11EdgeS002G031082P02LogH1_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 1 5 = q11EdgeS002G031082P02LogH1 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH1 = N3.frac (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949) (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P02LogH2 = N3.frac (6688552076698693120506682878100486159935684200537741987644728470125945504) (33377124202255995807415814418870099496311075502083238333426768945321734375) := rfl
  have hInt19 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33377124202255995807415814418870099496311075502083238333426768945321734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2998609054470798541081 : Int) * (6688552076698693120506682878100486159935684200537741987644728470125945504 : Int) * (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) = (20056352818488164180772889881732773743505265750031776947272149689352363999680673451608911249824 : Int) * 1091506889931921685971225 * 33377124202255995807415814418870099496311075502083238333426768945321734375 := rfl
  have hBridge23 : ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH2) = N3.frac (20056352818488164180772889881732773743505265750031776947272149689352363999680673451608911249824) (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 + (20056352818488164180772889881732773743505265750031776947272149689352363999680673451608911249824 : Int) * 3) * (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) = (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949 : Int) * 3 * 36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH2)) = N3.frac (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949) (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949 : Int) * 36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 = (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949 : Int) * 36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH2)) = q11EdgeS002G031082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 1 4 q11EdgeS002G031082P02LogH2 q11EdgeS002G031082P02LogH1 q11EdgeS002G031082P02LogH2_exact hBridge32
theorem q11EdgeS002G031082P02LogH0_exact : hsum (q11EdgeS002G031082P02LogY ^ 2) 0 6 = q11EdgeS002G031082P02LogH0 := by
  have hBridge1 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt2 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge6 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge8 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P02LogH0 = N3.frac (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244) (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P02LogH1 = N3.frac (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949) (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375) := rfl
  have hInt19 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2998609054470798541081 : Int) * (12163843363777126372443061087641134771502542690820021657524790170784151324583989543382450025702949 : Int) * (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) = (36474610847786626488114013734660557230464953026821137019849909283471057079599471101598816398050412416020585340679347869 : Int) * 1091506889931921685971225 * 36431361032875914624786864593278205993277112275209969641732554063284396881752926609792523343359375 := rfl
  have hBridge23 : ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH1) = N3.frac (36474610847786626488114013734660557230464953026821137019849909283471057079599471101598816398050412416020585340679347869) (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 + (36474610847786626488114013734660557230464953026821137019849909283471057079599471101598816398050412416020585340679347869 : Int) * 1) * (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) = (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244 : Int) * 1 * 39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH1)) = N3.frac (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244) (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244 : Int) * 39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 = (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244 : Int) * 39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P02LogY ^ 2) * q11EdgeS002G031082P02LogH1)) = q11EdgeS002G031082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 0 5 q11EdgeS002G031082P02LogH1 q11EdgeS002G031082P02LogH0 q11EdgeS002G031082P02LogH1_exact hBridge32
theorem q11EdgeS002G031082P02LogP0_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P02LogP0 := by
  have hBridge1 : q11EdgeS002G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P02LogP1_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P02LogP1 := by
  have hBridge1 : q11EdgeS002G031082P02LogP1 = N3.frac (2998609054470798541081) (1091506889931921685971225) := rfl
  have hBridge2 : q11EdgeS002G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt4 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge8 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge10 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2998609054470798541081 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1 * 1091506889931921685971225 := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogP0 * (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2998609054470798541081 : Int) * 1091506889931921685971225 = (2998609054470798541081 : Int) * 1091506889931921685971225 := rfl
  have hBridge19 : (q11EdgeS002G031082P02LogP0 * (q11EdgeS002G031082P02LogY ^ 2)) = q11EdgeS002G031082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 0 q11EdgeS002G031082P02LogP0 q11EdgeS002G031082P02LogP1 q11EdgeS002G031082P02LogP0_exact hBridge19
theorem q11EdgeS002G031082P02LogP2_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P02LogP2 := by
  have hBridge1 : q11EdgeS002G031082P02LogP2 = N3.frac (8991656261554256452012606361031998044648561) (1191387290768856202360651515321500502971528000625) := rfl
  have hBridge2 : q11EdgeS002G031082P02LogP1 = N3.frac (2998609054470798541081) (1091506889931921685971225) := rfl
  have hBridge3 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt4 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge8 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge10 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge9.trans hBridge8
  have hInt11 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1191387290768856202360651515321500502971528000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2998609054470798541081 : Int) * (2998609054470798541081 : Int) * (1191387290768856202360651515321500502971528000625 : Int) = (8991656261554256452012606361031998044648561 : Int) * 1091506889931921685971225 * 1091506889931921685971225 := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogP1 * (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (8991656261554256452012606361031998044648561) (1191387290768856202360651515321500502971528000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1191387290768856202360651515321500502971528000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1191387290768856202360651515321500502971528000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8991656261554256452012606361031998044648561 : Int) * 1191387290768856202360651515321500502971528000625 = (8991656261554256452012606361031998044648561 : Int) * 1191387290768856202360651515321500502971528000625 := rfl
  have hBridge19 : (q11EdgeS002G031082P02LogP1 * (q11EdgeS002G031082P02LogY ^ 2)) = q11EdgeS002G031082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 1 q11EdgeS002G031082P02LogP1 q11EdgeS002G031082P02LogP2 q11EdgeS002G031082P02LogP1_exact hBridge19
theorem q11EdgeS002G031082P02LogP3_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P02LogP3 := by
  have hBridge1 : q11EdgeS002G031082P02LogP3 = N3.frac (26962461880585644159084500443461808481387676311650281218166034441) (1300407436451532304185031730605328551804327616964282012990653335532015625) := rfl
  have hBridge2 : q11EdgeS002G031082P02LogP2 = N3.frac (8991656261554256452012606361031998044648561) (1191387290768856202360651515321500502971528000625) := rfl
  have hBridge3 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt4 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge8 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge10 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge9.trans hBridge8
  have hInt11 : (1191387290768856202360651515321500502971528000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1300407436451532304185031730605328551804327616964282012990653335532015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8991656261554256452012606361031998044648561 : Int) * (2998609054470798541081 : Int) * (1300407436451532304185031730605328551804327616964282012990653335532015625 : Int) = (26962461880585644159084500443461808481387676311650281218166034441 : Int) * 1191387290768856202360651515321500502971528000625 * 1091506889931921685971225 := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogP2 * (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (26962461880585644159084500443461808481387676311650281218166034441) (1300407436451532304185031730605328551804327616964282012990653335532015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1300407436451532304185031730605328551804327616964282012990653335532015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1300407436451532304185031730605328551804327616964282012990653335532015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26962461880585644159084500443461808481387676311650281218166034441 : Int) * 1300407436451532304185031730605328551804327616964282012990653335532015625 = (26962461880585644159084500443461808481387676311650281218166034441 : Int) * 1300407436451532304185031730605328551804327616964282012990653335532015625 := rfl
  have hBridge19 : (q11EdgeS002G031082P02LogP2 * (q11EdgeS002G031082P02LogY ^ 2)) = q11EdgeS002G031082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 2 q11EdgeS002G031082P02LogP2 q11EdgeS002G031082P02LogP3 q11EdgeS002G031082P02LogP2_exact hBridge19
theorem q11EdgeS002G031082P02LogP4_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P02LogP4 := by
  have hBridge1 : q11EdgeS002G031082P02LogP4 = N3.frac (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721) (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625) := rfl
  have hBridge2 : q11EdgeS002G031082P02LogP3 = N3.frac (26962461880585644159084500443461808481387676311650281218166034441) (1300407436451532304185031730605328551804327616964282012990653335532015625) := rfl
  have hBridge3 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt4 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge8 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge10 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge9.trans hBridge8
  have hInt11 : (1300407436451532304185031730605328551804327616964282012990653335532015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26962461880585644159084500443461808481387676311650281218166034441 : Int) * (2998609054470798541081 : Int) * (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 : Int) = (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721 : Int) * 1300407436451532304185031730605328551804327616964282012990653335532015625 * 1091506889931921685971225 := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogP3 * (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721) (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721 : Int) * 1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 = (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721 : Int) * 1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 := rfl
  have hBridge19 : (q11EdgeS002G031082P02LogP3 * (q11EdgeS002G031082P02LogY ^ 2)) = q11EdgeS002G031082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 3 q11EdgeS002G031082P02LogP3 q11EdgeS002G031082P02LogP4 q11EdgeS002G031082P02LogP3_exact hBridge19
theorem q11EdgeS002G031082P02LogP5_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P02LogP5 := by
  have hBridge1 : q11EdgeS002G031082P02LogP5 = N3.frac (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401) (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625) := rfl
  have hBridge2 : q11EdgeS002G031082P02LogP4 = N3.frac (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721) (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625) := rfl
  have hBridge3 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt4 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge8 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge10 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge9.trans hBridge8
  have hInt11 : (1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80849882325947867115184796288801185896884593630315009092336435631054373303249999370721 : Int) * (2998609054470798541081 : Int) * (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 : Int) = (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401 : Int) * 1419403676605555115251436282854995038699108270462726089937631976491599878509854283498410000390625 * 1091506889931921685971225 := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogP4 * (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401) (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401 : Int) * 1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 = (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401 : Int) * 1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 := rfl
  have hBridge19 : (q11EdgeS002G031082P02LogP4 * (q11EdgeS002G031082P02LogY ^ 2)) = q11EdgeS002G031082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 4 q11EdgeS002G031082P02LogP4 q11EdgeS002G031082P02LogP5 q11EdgeS002G031082P02LogP4_exact hBridge19
theorem q11EdgeS002G031082P02LogP6_exact : (q11EdgeS002G031082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P02LogP6 := by
  have hBridge1 : q11EdgeS002G031082P02LogP6 = N3.frac (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481) (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625) := rfl
  have hBridge2 : q11EdgeS002G031082P02LogP5 = N3.frac (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401) (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625) := rfl
  have hBridge3 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hInt4 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge8 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge10 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge9.trans hBridge8
  have hInt11 : (1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (242437189195485860109208773783037493110815034311689254320550209632497091266141400267493147607483614867089401 : Int) * (2998609054470798541081 : Int) * (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 : Int) = (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481 : Int) * 1549288892609664611342136009057497638999338066313896488754559740095568001166677768319426320960899047391250160832509765625 * 1091506889931921685971225 := rfl
  have hBridge15 : (q11EdgeS002G031082P02LogP5 * (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481) (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481 : Int) * 1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 = (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481 : Int) * 1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 := rfl
  have hBridge19 : (q11EdgeS002G031082P02LogP5 * (q11EdgeS002G031082P02LogY ^ 2)) = q11EdgeS002G031082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02LogY ^ 2) 5 q11EdgeS002G031082P02LogP5 q11EdgeS002G031082P02LogP6 q11EdgeS002G031082P02LogP5_exact hBridge19
def q11EdgeS002G031082P02LogPositive : QI := ⟨((1408881607503 : Rat) / 1099511627776), ((1408881607505 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P02LogPositive_exact : logPos q11EdgeS002G031082P02LogArgument q11EdgeS002G031082P02LogK = q11EdgeS002G031082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P02LogArgument q11EdgeS002G031082P02LogK q11EdgeS002G031082P02LogDown q11EdgeS002G031082P02LogUp q11EdgeS002G031082P02LogY q11EdgeS002G031082P02LogH0 q11EdgeS002G031082P02LogP6 q11EdgeS002G031082P02LogPositive
    q11EdgeS002G031082P02LogDown_exact q11EdgeS002G031082P02LogUp_exact q11EdgeS002G031082P02LogY_exact q11EdgeS002G031082P02LogH0_exact q11EdgeS002G031082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02LogDown = N3.frac (494996257147) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P02LogUp = N3.frac (989992514295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P02LogY = N3.frac (-54759556741) (1044752071035) := rfl
  have hBridge7 : q11EdgeS002G031082P02LogH0 = N3.frac (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244) (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375) := rfl
  have hBridge8 : q11EdgeS002G031082P02LogP6 = N3.frac (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481) (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (494996257147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494996257146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1044752071035 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044752071034 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54759556741 : Int) * 1 < (0 : Int) * 1044752071035 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54759556740 rfl
  have hBridge16 : q11EdgeS002G031082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082P02LogY) = N3.frac (54759556741) (1044752071035) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54759556741) (1044752071035))
  have hInt18 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54759556741 : Int) * (39801556187829178317602938246210433291546808655083497681720216571736383087024328857966874387727792628791441380041763332244 : Int) * (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) = (-2179515574447531543698185016001679250054652864205514689394900157846806966548021476945280787933199694518986484505572284141708552856804 : Int) * 1044752071035 * 39765081576981391691114824232475772734316343702056676544700366662452912029944729386865275571329742216375420794701083984375 := rfl
  have hBridge22 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0) = N3.frac (-2179515574447531543698185016001679250054652864205514689394900157846806966548021476945280787933199694518986484505572284141708552856804) (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2179515574447531543698185016001679250054652864205514689394900157846806966548021476945280787933199694518986484505572284141708552856804 : Int) * (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) = (-4359031148895063087396370032003358500109305728411029378789800315693613933096042953890561575866399389037972969011144568283417105713608 : Int) * 1 * 41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) = N3.frac (-4359031148895063087396370032003358500109305728411029378789800315693613933096042953890561575866399389037972969011144568283417105713608) (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1766737915681694682563933732669725144867792162263671178945237043621302464437755960432306080765815499225442367948770453072911028692073849835373626717529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54759556741 : Int) * (726974350662033951029463976892434004493851600187647362456894734824343605111504270221418452636949042739871155983074425711598182481 : Int) * (1766737915681694682563933732669725144867792162263671178945237043621302464437755960432306080765815499225442367948770453072911028692073849835373626717529296875 : Int) = (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * 1044752071035 * 1691059500778446028116739786472880083279817072838209842989533254647808973355059897617450125494132420660353716806040265781583331639759375244140625 := rfl
  have hBridge32 : ((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) = N3.frac (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421) (1766737915681694682563933732669725144867792162263671178945237043621302464437755960432306080765815499225442367948770453072911028692073849835373626717529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1044752071035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54759556741 : Int) * (-54759556741 : Int) * (1091506889931921685971225 : Int) = (2998609054470798541081 : Int) * 1044752071035 * 1044752071035 := rfl
  have hBridge37 : (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) = N3.frac (2998609054470798541081) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082P02LogY ^ 2) = (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogY) := pow_two q11EdgeS002G031082P02LogY
  have hBridge39 : (q11EdgeS002G031082P02LogY ^ 2) = N3.frac (2998609054470798541081) (1091506889931921685971225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1091506889931921685971225 - (2998609054470798541081 : Int) * 1) * (1091506889931921685971225 : Int) = (1088508280877450887430144 : Int) * 1 * 1091506889931921685971225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2)) = N3.frac (1088508280877450887430144) (1091506889931921685971225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1766737915681694682563933732669725144867792162263671178945237043621302464437755960432306080765815499225442367948770453072911028692073849835373626717529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1091506889931921685971225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1761884298760256447806360791854743776707307008263493224015182744137554120263691090407516753379605244956533019864292681664507474779812829143131750400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1088508280877450887430144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * 1091506889931921685971225 * (1761884298760256447806360791854743776707307008263493224015182744137554120263691090407516753379605244956533019864292681664507474779812829143131750400000000000 : Int) = (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * 1766737915681694682563933732669725144867792162263671178945237043621302464437755960432306080765815499225442367948770453072911028692073849835373626717529296875 * (1088508280877450887430144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))) = N3.frac (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421) (1761884298760256447806360791854743776707307008263493224015182744137554120263691090407516753379605244956533019864292681664507474779812829143131750400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1761884298760256447806360791854743776707307008263493224015182744137554120263691090407516753379605244956533019864292681664507474779812829143131750400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * (880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 : Int) = (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * 1 * 1761884298760256447806360791854743776707307008263493224015182744137554120263691090407516753379605244956533019864292681664507474779812829143131750400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2)))) = N3.frac (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421) (880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G031082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G031082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((989992514295 : Int) * 549755813888 - (494996257147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G031082P02LogUp - q11EdgeS002G031082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989992514294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (494996257147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (989992514294 : Int) = (1 : Int) * 1099511627776 * (494996257147 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082P02LogUp - q11EdgeS002G031082P02LogDown) / q11EdgeS002G031082P02LogDown) = N3.frac (1) (989992514294) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1938072728636282092586996871040218154378037709089842546416701018551309532290060199448268428717565769452186321850721949830958222257794112057444925440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4359031148895063087396370032003358500109305728411029378789800315693613933096042953890561575866399389037972969011144568283417105713608 : Int) * 880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 - (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * 41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125) * (1938072728636282092586996871040218154378037709089842546416701018551309532290060199448268428717565769452186321850721949830958222257794112057444925440000000000 : Int) = (-203350350093215434937356150620702871634706312763689815714560654672479059178968171498425797100305787437197136651004432401113089073054021950263671869043219707 : Int) * 41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 * 880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) = N3.frac (-203350350093215434937356150620702871634706312763689815714560654672479059178968171498425797100305787437197136651004432401113089073054021950263671869043219707) (1938072728636282092586996871040218154378037709089842546416701018551309532290060199448268428717565769452186321850721949830958222257794112057444925440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1938072728636282092586996871040218154378037709089842546416701018551309532290060199448268428717565769452186321850721949830958222257794112057444925440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (94632457452943461552099456593760652069240122514152468086752979421450660756350595676184981870974891086532535246617282706589756946181353127804928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-203350350093215434937356150620702871634706312763689815714560654672479059178968171498425797100305787437197136651004432401113089073054021950263671869043219707 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1938072728636282092586996871040218154378037709089842546416701018551309532290060199448268428717565769452186321850721949830958222257794112057444925440000000000) * (94632457452943461552099456593760652069240122514152468086752979421450660756350595676184981870974891086532535246617282706589756946181353127804928000000000000000000000 : Int) = (121259225832788202578260758135363442326173255538264728324324297527425702585310757488016721647663694711410576052622093834444460371309146818928798101114396347698954577 : Int) * 1938072728636282092586996871040218154378037709089842546416701018551309532290060199448268428717565769452186321850721949830958222257794112057444925440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogK : Rat) * L2.lo)) = N3.frac (121259225832788202578260758135363442326173255538264728324324297527425702585310757488016721647663694711410576052622093834444460371309146818928798101114396347698954577) (94632457452943461552099456593760652069240122514152468086752979421450660756350595676184981870974891086532535246617282706589756946181353127804928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9690363643181410462934984355201090771890188545449212732083505092756547661450300997241342143587828847260931609253609749154791111288970560287224627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4359031148895063087396370032003358500109305728411029378789800315693613933096042953890561575866399389037972969011144568283417105713608 : Int) * 880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 + (39808793204329279055866348005456752722678915686109121991757320398277792312183915717053560390677432179039608669084425650380249975360791654421 : Int) * 41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125) * (9690363643181410462934984355201090771890188545449212732083505092756547661450300997241342143587828847260931609253609749154791111288970560287224627200000000000 : Int) = (-1016751750466076298893330257859375129113875443769889179636658178961711477233792095380698117455383162007657088351514223134174725507905801385818901407799701273 : Int) * 41544651332427032752948753624869067869638984897572591809024815824121550616451421963510122379672741049450891966333563046435250830078125 * 880942149380128223903180395927371888353653504131746612007591372068777060131845545203758376689802622478266509932146340832253737389906414571565875200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) = N3.frac (-1016751750466076298893330257859375129113875443769889179636658178961711477233792095380698117455383162007657088351514223134174725507905801385818901407799701273) (9690363643181410462934984355201090771890188545449212732083505092756547661450300997241342143587828847260931609253609749154791111288970560287224627200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9690363643181410462934984355201090771890188545449212732083505092756547661450300997241342143587828847260931609253609749154791111288970560287224627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989992514294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1384337663311630066133569193600155824555741220778458961726215013250935380207185856748763163369689835322990229893372821307827301612710080041032089600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1016751750466076298893330257859375129113875443769889179636658178961711477233792095380698117455383162007657088351514223134174725507905801385818901407799701273 : Int) * 989992514294 + (1 : Int) * 9690363643181410462934984355201090771890188545449212732083505092756547661450300997241342143587828847260931609253609749154791111288970560287224627200000000000) * (1384337663311630066133569193600155824555741220778458961726215013250935380207185856748763163369689835322990229893372821307827301612710080041032089600000000000 : Int) = (-145250250065183996968070550691902354652125364335855028289292036146028249407665447634684149048485486835818555207192108874161332094116095786309861801114243039 : Int) * 9690363643181410462934984355201090771890188545449212732083505092756547661450300997241342143587828847260931609253609749154791111288970560287224627200000000000 * 989992514294 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogUp - q11EdgeS002G031082P02LogDown) / q11EdgeS002G031082P02LogDown)) = N3.frac (-145250250065183996968070550691902354652125364335855028289292036146028249407665447634684149048485486835818555207192108874161332094116095786309861801114243039) (1384337663311630066133569193600155824555741220778458961726215013250935380207185856748763163369689835322990229893372821307827301612710080041032089600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1384337663311630066133569193600155824555741220778458961726215013250935380207185856748763163369689835322990229893372821307827301612710080041032089600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13518922493277637364585636656251521724177160359164638298107568488778665822335799382312140267282127298076076463802468958084250992311621875400704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-145250250065183996968070550691902354652125364335855028289292036146028249407665447634684149048485486835818555207192108874161332094116095786309861801114243039 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1384337663311630066133569193600155824555741220778458961726215013250935380207185856748763163369689835322990229893372821307827301612710080041032089600000000000) * (13518922493277637364585636656251521724177160359164638298107568488778665822335799382312140267282127298076076463802468958084250992311621875400704000000000000000000000 : Int) = (17322746547554828599251631220155939161181173757388635940990998136494821317300741212343422620264778836186079058147817335697643311868054259212845751275263008352326169 : Int) * 1384337663311630066133569193600155824555741220778458961726215013250935380207185856748763163369689835322990229893372821307827301612710080041032089600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogUp - q11EdgeS002G031082P02LogDown) / q11EdgeS002G031082P02LogDown)) + ((q11EdgeS002G031082P02LogK : Rat) * L2.hi)) = N3.frac (17322746547554828599251631220155939161181173757388635940990998136494821317300741212343422620264778836186079058147817335697643311868054259212845751275263008352326169) (13518922493277637364585636656251521724177160359164638298107568488778665822335799382312140267282127298076076463802468958084250992311621875400704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (94632457452943461552099456593760652069240122514152468086752979421450660756350595676184981870974891086532535246617282706589756946181353127804928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1408881607503 : Int) * 94632457452943461552099456593760652069240122514152468086752979421450660756350595676184981870974891086532535246617282706589756946181353127804928000000000000000000000 ≤ (121259225832788202578260758135363442326173255538264728324324297527425702585310757488016721647663694711410576052622093834444460371309146818928798101114396347698954577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308718977568418047012694072945058430867388584776722719480405866737420337747919963788627817060504116199222209462622034000334932671162354372983846106818970755530752 rfl
  have hInt115 : (121259225832788202578260758135363442326173255538264728324324297527425702585310757488016721647663694711410576052622093834444460371309146818928798101114396347698954577 : Int) * 1099511627776 < ((1408881607503 : Int)+1) * 94632457452943461552099456593760652069240122514152468086752979421450660756350595676184981870974891086532535246617282706589756946181353127804928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90323738475375043505086762520815593638372733929375745367272573554713240418602675712396354053914386970333313037154660672589422013510190773431944153893181029244469247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogK : Rat) * L2.lo))) = N3.frac (1408881607503) 1099511627776 := root129_rdn_cert (1408881607503 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13518922493277637364585636656251521724177160359164638298107568488778665822335799382312140267282127298076076463802468958084250992311621875400704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1408881607505 : Int)-1) * 13518922493277637364585636656251521724177160359164638298107568488778665822335799382312140267282127298076076463802468958084250992311621875400704000000000000000000000 < (17322746547554828599251631220155939161181173757388635940990998136494821317300741212343422620264778836186079058147817335697643311868054259212845751275263008352326169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112421779253125168006289959441000330811606492755990041140928146717459076265824671254377493407862047889260404627696085278985165050830780587242155984829793272070143 rfl
  have hInt119 : (17322746547554828599251631220155939161181173757388635940990998136494821317300741212343422620264778836186079058147817335697643311868054259212845751275263008352326169 : Int) * 1099511627776 ≤ (1408881607505 : Int) * 13518922493277637364585636656251521724177160359164638298107568488778665822335799382312140267282127298076076463802468958084250992311621875400704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11406500714024512196579346696810521393365553866408648256966640342061206746069974711057762773874265250186816059174772872805265827260791094813461844015170206727929856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogUp - q11EdgeS002G031082P02LogDown) / q11EdgeS002G031082P02LogDown)) + ((q11EdgeS002G031082P02LogK : Rat) * L2.hi))) = N3.frac (1408881607505) 1099511627776 := root129_rup_cert (1408881607505 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082P02LogPositive.lo = N3.frac (1408881607503) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G031082P02LogPositive.hi = N3.frac (1408881607505) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1408881607503 : Int) * 1099511627776 = (1408881607503 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogK : Rat) * L2.lo))) = q11EdgeS002G031082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1408881607505 : Int) * 1099511627776 = (1408881607505 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082P02LogY * q11EdgeS002G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P02LogY) * q11EdgeS002G031082P02LogP6) / ((1 : Rat) - (q11EdgeS002G031082P02LogY ^ 2))))) + ((q11EdgeS002G031082P02LogUp - q11EdgeS002G031082P02LogDown) / q11EdgeS002G031082P02LogDown)) + ((q11EdgeS002G031082P02LogK : Rat) * L2.hi))) = q11EdgeS002G031082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082P02LogValue : QI := ⟨((1408881607503 : Rat) / 1099511627776), ((1408881607505 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P02LogValue_exact : logI q11EdgeS002G031082P02LogArgument = q11EdgeS002G031082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P02LogArgument q11EdgeS002G031082P02LogK q11EdgeS002G031082P02LogPositive q11EdgeS002G031082P02LogValue q11EdgeS002G031082P02LogK_exact q11EdgeS002G031082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02LogArgument = N3.frac (233901117348537949100606247404612099161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (233901117348537949100606247404612099161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233901117348537949100606247404612099160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P02LogPositive.lo = N3.frac (1408881607503) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G031082P02LogPositive.hi = N3.frac (1408881607505) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082P02LogValue.lo = N3.frac (1408881607503) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G031082P02LogValue.hi = N3.frac (1408881607505) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1408881607503 : Int) * 1099511627776 = (1408881607503 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G031082P02LogPositive.lo = q11EdgeS002G031082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1408881607505 : Int) * 1099511627776 = (1408881607505 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082P02LogPositive.hi = q11EdgeS002G031082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P02AtanMagnitude : Rat := ((15212971464998888869 : Rat) / 1570546578000000000)
def q11EdgeS002G031082P02AtanReduced : Rat := ((1570546578000000000 : Rat) / 15212971464998888869)
def q11EdgeS002G031082P02AtanRatio : Rat := ((1570546578000000000 : Rat) / 15212971464998888869)
def q11EdgeS002G031082P02AtanDown : Rat := ((28377661597 : Rat) / 274877906944)
def q11EdgeS002G031082P02AtanUp : Rat := ((113510646389 : Rat) / 1099511627776)
def q11EdgeS002G031082P02AtanIndex : Nat := 0
theorem q11EdgeS002G031082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P02AtanArgument = q11EdgeS002G031082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P02AtanArgument = N3.frac (15212971464998888869) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (15212971464998888869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15212971464998888869 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P02AtanMagnitude = N3.frac (15212971464998888869) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15212971464998888869 : Int) * 1570546578000000000 = (15212971464998888869 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P02AtanArgument = q11EdgeS002G031082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P02AtanMagnitude = q11EdgeS002G031082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P02AtanMagnitude = N3.frac (15212971464998888869) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (15212971464998888869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13642424886998888868 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (15212971464998888869 : Int) = (1570546578000000000 : Int) * 1 * (15212971464998888869 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P02AtanMagnitude) = N3.frac (1570546578000000000) (15212971464998888869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P02AtanReduced = N3.frac (1570546578000000000) (15212971464998888869) := rfl
  have hInt14 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 15212971464998888869 = (1570546578000000000 : Int) * 15212971464998888869 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P02AtanMagnitude) = q11EdgeS002G031082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P02AtanIndex_exact : atIdx q11EdgeS002G031082P02AtanReduced = q11EdgeS002G031082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P02AtanReduced = N3.frac (1570546578000000000) (15212971464998888869) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15212971464998888869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15212971464998888868 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1570546578000000000 : Int) * 8 < (1 : Int) * 15212971464998888869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2648598840998888868 rfl
  have hBridge13 : q11EdgeS002G031082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082P02AtanIndex]
theorem q11EdgeS002G031082P02AtanRatio_exact : (q11EdgeS002G031082P02AtanReduced - (q11EdgeS002G031082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P02AtanReduced * ((q11EdgeS002G031082P02AtanIndex : Rat) / 4)) = q11EdgeS002G031082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P02AtanReduced = N3.frac (1570546578000000000) (15212971464998888869) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 1 - (0 : Int) * 15212971464998888869) * (15212971464998888869 : Int) = (1570546578000000000 : Int) * 15212971464998888869 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082P02AtanReduced - ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1570546578000000000) (15212971464998888869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15212971464998888869 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082P02AtanReduced * ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P02AtanReduced * ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1570546578000000000 : Int) * 1 * (15212971464998888869 : Int) = (1570546578000000000 : Int) * 15212971464998888869 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P02AtanReduced - ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P02AtanReduced * ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1570546578000000000) (15212971464998888869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P02AtanRatio = N3.frac (1570546578000000000) (15212971464998888869) := rfl
  have hInt35 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15212971464998888869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1570546578000000000 : Int) * 15212971464998888869 = (1570546578000000000 : Int) * 15212971464998888869 := rfl
  have hBridge38 : ((q11EdgeS002G031082P02AtanReduced - ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P02AtanReduced * ((q11EdgeS002G031082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P02AtanDown_exact : rdn q11EdgeS002G031082P02AtanRatio = q11EdgeS002G031082P02AtanDown := by
  have hBridge1 : q11EdgeS002G031082P02AtanRatio = N3.frac (1570546578000000000) (15212971464998888869) := rfl
  have hInt2 : 0 < (15212971464998888869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113510646388 : Int) * 15212971464998888869 ≤ (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583357306031744828 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 < ((113510646388 : Int)+1) * 15212971464998888869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14629614158967144040 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P02AtanRatio) = N3.frac (113510646388) 1099511627776 := root129_rdn_cert (113510646388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113510646388 : Int) * 274877906944 = (28377661597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P02AtanRatio) = q11EdgeS002G031082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P02AtanUp_exact : rup q11EdgeS002G031082P02AtanRatio = q11EdgeS002G031082P02AtanUp := by
  have hBridge1 : q11EdgeS002G031082P02AtanRatio = N3.frac (1570546578000000000) (15212971464998888869) := rfl
  have hInt2 : 0 < (15212971464998888869 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113510646389 : Int)-1) * 15212971464998888869 < (1570546578000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583357306031744827 rfl
  have hInt4 : (1570546578000000000 : Int) * 1099511627776 ≤ (113510646389 : Int) * 15212971464998888869 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14629614158967144041 rfl
  have hBridge5 : (rup q11EdgeS002G031082P02AtanRatio) = N3.frac (113510646389) 1099511627776 := root129_rup_cert (113510646389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P02AtanUp = N3.frac (113510646389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113510646389 : Int) * 1099511627776 = (113510646389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P02AtanRatio) = q11EdgeS002G031082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P02AtanH0 : Rat := ((8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G031082P02AtanH1 : Rat := ((37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G031082P02AtanH2 : Rat := ((296674874345731888875229205126398484974333995222608557001893251493809853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G031082P02AtanH3 : Rat := ((560545790325778086148003335196697975572071931759 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G031082P02AtanH4 : Rat := ((823888875885632920296815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G031082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P02AtanP1 : Rat := ((805291677713848590409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G031082P02AtanP2 : Rat := ((648494686195184986498679261814916246787281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G031082P02AtanP3 : Rat := ((522227373834636284730903375087137855376654000579730316719787929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G031082P02AtanP4 : Rat := ((420545358023391449100847673565241408873583132382497759039770315836550670754063372961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G031082P02AtanP5 : Rat := ((338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G031082P02AtanP6 : Rat := ((272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G031082P02AtanH6_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 6 0 = q11EdgeS002G031082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P02AtanH5_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 5 1 = q11EdgeS002G031082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-805291677713848590409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH6)) = q11EdgeS002G031082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P02AtanDown ^ 2) 5 0 q11EdgeS002G031082P02AtanH6 q11EdgeS002G031082P02AtanH5 q11EdgeS002G031082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2f68a05688288e6 : q11EdgeS002G031082P02AtanH4 = N3.frac (823888875885632920296815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanH4_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 4 2 = q11EdgeS002G031082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH4 = N3.frac (823888875885632920296815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2f68a05688288e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-805291677713848590409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-805291677713848590409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH5) = N3.frac (-805291677713848590409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-805291677713848590409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823888875885632920296815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH5)) = N3.frac (823888875885632920296815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823888875885632920296815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823888875885632920296815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH5)) = q11EdgeS002G031082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P02AtanDown ^ 2) 4 1 q11EdgeS002G031082P02AtanH5 q11EdgeS002G031082P02AtanH4 q11EdgeS002G031082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_686fb1ebefc1c9a7 : q11EdgeS002G031082P02AtanH3 = N3.frac (560545790325778086148003335196697975572071931759) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanH3_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 3 3 = q11EdgeS002G031082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH3 = N3.frac (560545790325778086148003335196697975572071931759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_686fb1ebefc1c9a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P02AtanH4 = N3.frac (823888875885632920296815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2f68a05688288e6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-805291677713848590409 : Int) * (823888875885632920296815 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-663470855111718107296844100757442633642247335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH4) = N3.frac (-663470855111718107296844100757442633642247335) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-663470855111718107296844100757442633642247335 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560545790325778086148003335196697975572071931759 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH4)) = N3.frac (560545790325778086148003335196697975572071931759) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560545790325778086148003335196697975572071931759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560545790325778086148003335196697975572071931759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH4)) = q11EdgeS002G031082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P02AtanDown ^ 2) 3 2 q11EdgeS002G031082P02AtanH4 q11EdgeS002G031082P02AtanH3 q11EdgeS002G031082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d9a6723a7fd89b73 : q11EdgeS002G031082P02AtanH2 = N3.frac (296674874345731888875229205126398484974333995222608557001893251493809853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanH2_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 2 4 = q11EdgeS002G031082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH2 = N3.frac (296674874345731888875229205126398484974333995222608557001893251493809853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d9a6723a7fd89b73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P02AtanH3 = N3.frac (560545790325778086148003335196697975572071931759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_686fb1ebefc1c9a7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-805291677713848590409 : Int) * (560545790325778086148003335196697975572071931759 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-451402859926881033607731631695035986990932426904262133716715789899431 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH3) = N3.frac (-451402859926881033607731631695035986990932426904262133716715789899431) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-451402859926881033607731631695035986990932426904262133716715789899431 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296674874345731888875229205126398484974333995222608557001893251493809853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH3)) = N3.frac (296674874345731888875229205126398484974333995222608557001893251493809853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296674874345731888875229205126398484974333995222608557001893251493809853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296674874345731888875229205126398484974333995222608557001893251493809853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH3)) = q11EdgeS002G031082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P02AtanDown ^ 2) 2 3 q11EdgeS002G031082P02AtanH3 q11EdgeS002G031082P02AtanH2 q11EdgeS002G031082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_38a47add37d66772 : q11EdgeS002G031082P02AtanH1 = N3.frac (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanH1_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 1 5 = q11EdgeS002G031082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH1 = N3.frac (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_38a47add37d66772
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P02AtanH2 = N3.frac (296674874345731888875229205126398484974333995222608557001893251493809853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d9a6723a7fd89b73
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-805291677713848590409 : Int) * (296674874345731888875229205126398484974333995222608557001893251493809853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-238909807297419651446178875354637829491509800144685922215833167254215916364639378153125499877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH2) = N3.frac (-238909807297419651446178875354637829491509800144685922215833167254215916364639378153125499877) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-238909807297419651446178875354637829491509800144685922215833167254215916364639378153125499877 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH2)) = N3.frac (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH2)) = q11EdgeS002G031082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P02AtanDown ^ 2) 1 4 q11EdgeS002G031082P02AtanH2 q11EdgeS002G031082P02AtanH1 q11EdgeS002G031082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e52dd36f346ac083 : q11EdgeS002G031082P02AtanH0 = N3.frac (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanH0_exact : hsum (-q11EdgeS002G031082P02AtanDown ^ 2) 0 6 = q11EdgeS002G031082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge8 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (-805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P02AtanH0 = N3.frac (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e52dd36f346ac083
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P02AtanH1 = N3.frac (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_38a47add37d66772
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-805291677713848590409 : Int) * (37405515035363883222794697446450670586739626114801815989540042336814750503261822952116058008603 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-30122349958578770007233670358340357084318570434838627990017076706591105981505699428899106723408961410445927145288627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH1) = N3.frac (-30122349958578770007233670358340357084318570434838627990017076706591105981505699428899106723408961410445927145288627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-30122349958578770007233670358340357084318570434838627990017076706591105981505699428899106723408961410445927145288627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH1)) = N3.frac (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P02AtanDown ^ 2)) * q11EdgeS002G031082P02AtanH1)) = q11EdgeS002G031082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P02AtanDown ^ 2) 0 5 q11EdgeS002G031082P02AtanH1 q11EdgeS002G031082P02AtanH0 q11EdgeS002G031082P02AtanH1_exact hBridge33
theorem q11EdgeS002G031082P02AtanP0_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab2d9e2a555f2043 : q11EdgeS002G031082P02AtanP1 = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanP1_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP1 = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ab2d9e2a555f2043
  have hBridge2 : q11EdgeS002G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge10 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (805291677713848590409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02AtanP0 * (q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805291677713848590409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (805291677713848590409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P02AtanP0 * (q11EdgeS002G031082P02AtanDown ^ 2)) = q11EdgeS002G031082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02AtanDown ^ 2) 0 q11EdgeS002G031082P02AtanP0 q11EdgeS002G031082P02AtanP1 q11EdgeS002G031082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f280cc14429d8d24 : q11EdgeS002G031082P02AtanP2 = N3.frac (648494686195184986498679261814916246787281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanP2_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP2 = N3.frac (648494686195184986498679261814916246787281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f280cc14429d8d24
  have hBridge2 : q11EdgeS002G031082P02AtanP1 = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ab2d9e2a555f2043
  have hBridge3 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge10 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805291677713848590409 : Int) * (805291677713848590409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (648494686195184986498679261814916246787281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02AtanP1 * (q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (648494686195184986498679261814916246787281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648494686195184986498679261814916246787281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (648494686195184986498679261814916246787281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P02AtanP1 * (q11EdgeS002G031082P02AtanDown ^ 2)) = q11EdgeS002G031082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02AtanDown ^ 2) 1 q11EdgeS002G031082P02AtanP1 q11EdgeS002G031082P02AtanP2 q11EdgeS002G031082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db7c20e0ef917ac5 : q11EdgeS002G031082P02AtanP3 = N3.frac (522227373834636284730903375087137855376654000579730316719787929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanP3_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP3 = N3.frac (522227373834636284730903375087137855376654000579730316719787929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_db7c20e0ef917ac5
  have hBridge2 : q11EdgeS002G031082P02AtanP2 = N3.frac (648494686195184986498679261814916246787281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f280cc14429d8d24
  have hBridge3 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge10 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (648494686195184986498679261814916246787281 : Int) * (805291677713848590409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (522227373834636284730903375087137855376654000579730316719787929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02AtanP2 * (q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (522227373834636284730903375087137855376654000579730316719787929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522227373834636284730903375087137855376654000579730316719787929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (522227373834636284730903375087137855376654000579730316719787929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P02AtanP2 * (q11EdgeS002G031082P02AtanDown ^ 2)) = q11EdgeS002G031082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02AtanDown ^ 2) 2 q11EdgeS002G031082P02AtanP2 q11EdgeS002G031082P02AtanP3 q11EdgeS002G031082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc322e0e5985951d : q11EdgeS002G031082P02AtanP4 = N3.frac (420545358023391449100847673565241408873583132382497759039770315836550670754063372961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanP4_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP4 = N3.frac (420545358023391449100847673565241408873583132382497759039770315836550670754063372961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bc322e0e5985951d
  have hBridge2 : q11EdgeS002G031082P02AtanP3 = N3.frac (522227373834636284730903375087137855376654000579730316719787929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_db7c20e0ef917ac5
  have hBridge3 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge10 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (522227373834636284730903375087137855376654000579730316719787929 : Int) * (805291677713848590409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (420545358023391449100847673565241408873583132382497759039770315836550670754063372961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02AtanP3 * (q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (420545358023391449100847673565241408873583132382497759039770315836550670754063372961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420545358023391449100847673565241408873583132382497759039770315836550670754063372961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (420545358023391449100847673565241408873583132382497759039770315836550670754063372961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P02AtanP3 * (q11EdgeS002G031082P02AtanDown ^ 2)) = q11EdgeS002G031082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02AtanDown ^ 2) 3 q11EdgeS002G031082P02AtanP3 q11EdgeS002G031082P02AtanP4 q11EdgeS002G031082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4833c2c7e02adaa6 : q11EdgeS002G031082P02AtanP5 = N3.frac (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanP5_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP5 = N3.frac (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4833c2c7e02adaa6
  have hBridge2 : q11EdgeS002G031082P02AtanP4 = N3.frac (420545358023391449100847673565241408873583132382497759039770315836550670754063372961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bc322e0e5985951d
  have hBridge3 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge10 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420545358023391449100847673565241408873583132382497759039770315836550670754063372961 : Int) * (805291677713848590409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02AtanP4 * (q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P02AtanP4 * (q11EdgeS002G031082P02AtanDown ^ 2)) = q11EdgeS002G031082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02AtanDown ^ 2) 4 q11EdgeS002G031082P02AtanP4 q11EdgeS002G031082P02AtanP5 q11EdgeS002G031082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dbdbb1e1cc8fab10 : q11EdgeS002G031082P02AtanP6 = N3.frac (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanP6_exact : (q11EdgeS002G031082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P02AtanP6 = N3.frac (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dbdbb1e1cc8fab10
  have hBridge2 : q11EdgeS002G031082P02AtanP5 = N3.frac (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4833c2c7e02adaa6
  have hBridge3 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28377661597 : Int) * (28377661597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (805291677713848590409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P02AtanDown ^ 2) = (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanDown) := pow_two q11EdgeS002G031082P02AtanDown
  have hBridge10 : (q11EdgeS002G031082P02AtanDown ^ 2) = N3.frac (805291677713848590409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338661676917428016301927989557165805323224992897419169354203414447976924878056974134531745494265894531049 : Int) * (805291677713848590409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P02AtanP5 * (q11EdgeS002G031082P02AtanDown ^ 2)) = N3.frac (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P02AtanP5 * (q11EdgeS002G031082P02AtanDown ^ 2)) = q11EdgeS002G031082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P02AtanDown ^ 2) 5 q11EdgeS002G031082P02AtanP5 q11EdgeS002G031082P02AtanP6 q11EdgeS002G031082P02AtanP5_exact hBridge19
def q11EdgeS002G031082P02AtanSeries : QI := ⟨((237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Rat) / (45045 * 2 ^ 494)), ((237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G031082P02AtanShifted : QI := ⟨((237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Rat) / (45045 * 2 ^ 494)), ((237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G031082P02AtanPositive : QI := ⟨((64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G031082P02AtanValue : QI := ⟨((1613998883953 : Rat) / 1099511627776), ((1613998883955 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3821dd82bf9f6b62 : q11EdgeS002G031082P02AtanSeries.lo = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e31864d12c67f8e : q11EdgeS002G031082P02AtanSeries.hi = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanSeries_exact : atser q11EdgeS002G031082P02AtanRatio = q11EdgeS002G031082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P02AtanRatio q11EdgeS002G031082P02AtanDown q11EdgeS002G031082P02AtanUp q11EdgeS002G031082P02AtanH0 q11EdgeS002G031082P02AtanP6 q11EdgeS002G031082P02AtanSeries
    q11EdgeS002G031082P02AtanDown_exact q11EdgeS002G031082P02AtanUp_exact q11EdgeS002G031082P02AtanH0_exact q11EdgeS002G031082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02AtanDown = N3.frac (28377661597) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G031082P02AtanUp = N3.frac (113510646389) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P02AtanH0 = N3.frac (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e52dd36f346ac083
  have hBridge7 : q11EdgeS002G031082P02AtanP6 = N3.frac (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dbdbb1e1cc8fab10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (28377661597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28377661597 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28377661597 : Int) * (8502874616948100634401945951329011007578262465325334666037535213650373015158358973605502929100105582051739447005531213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (241291698481474200714959438685098906781743934734249293663586183192941380496984462318825217098995079944434978972338879749734927161 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanH0) = N3.frac (241291698481474200714959438685098906781743934734249293663586183192941380496984462318825217098995079944434978972338879749734927161) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28377661597 : Int) * (272721429982220958467617090766584907030201463833755241670975185397451125335096673888302148139541835343157623582405790734109041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) = N3.frac (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) / (13 : Rat)) = N3.frac (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((241291698481474200714959438685098906781743934734249293663586183192941380496984462318825217098995079944434978972338879749734927161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanH0) - ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) / (13 : Rat))) = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((241291698481474200714959438685098906781743934734249293663586183192941380496984462318825217098995079944434978972338879749734927161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7739196450285396085875029484747779807070763399408340513863886628193203981106206638882504536792081337992421411452218372585744570796198477 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (237009308536776081007056161293932277851451470803494887148362345612348370854558428424819741476398651738429766577231711669941047368903711034052639463910453 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanH0) + ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) / (13 : Rat))) = N3.frac (237009308536776081007056161293932277851451470803494887148362345612348370854558428424819741476398651738429766577231711669941047368903711034052639463910453) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113510646389 : Int) * 274877906944 - (28377661597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G031082P02AtanUp - q11EdgeS002G031082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((237009308536776081007056161293932277851451470803494887148362345612348370854558428424819741476398651738429766577231711669941047368903711034052639463910453 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanH0) + ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P02AtanUp - q11EdgeS002G031082P02AtanDown)) = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082P02AtanSeries.lo = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3821dd82bf9f6b62
  have hBridge52 : q11EdgeS002G031082P02AtanSeries.hi = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e31864d12c67f8e
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanH0) - ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) / (13 : Rat))) = q11EdgeS002G031082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanH0) + ((q11EdgeS002G031082P02AtanDown * q11EdgeS002G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P02AtanUp - q11EdgeS002G031082P02AtanDown)) = q11EdgeS002G031082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80ffb784ba84fa5d : q11EdgeS002G031082P02AtanShifted.lo = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19bbf906f1dace8f : q11EdgeS002G031082P02AtanShifted.hi = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanShifted_exact : atanS q11EdgeS002G031082P02AtanReduced = q11EdgeS002G031082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P02AtanReduced q11EdgeS002G031082P02AtanRatio q11EdgeS002G031082P02AtanIndex q11EdgeS002G031082P02AtanSeries q11EdgeS002G031082P02AtanShifted
    q11EdgeS002G031082P02AtanIndex_exact q11EdgeS002G031082P02AtanRatio_exact q11EdgeS002G031082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02AtanSeries.lo = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3821dd82bf9f6b62
  have hBridge5 : q11EdgeS002G031082P02AtanSeries.hi = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e31864d12c67f8e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082P02AtanSeries.lo) = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082P02AtanSeries.hi) = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082P02AtanShifted.lo = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80ffb784ba84fa5d
  have hBridge17 : q11EdgeS002G031082P02AtanShifted.hi = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19bbf906f1dace8f
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082P02AtanSeries.lo) = q11EdgeS002G031082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082P02AtanSeries.hi) = q11EdgeS002G031082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39ffbf7f80bd3e1e : q11EdgeS002G031082P02AtanPositive.lo = N3.frac (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_794e26efea035602 : q11EdgeS002G031082P02AtanPositive.hi = N3.frac (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P02AtanPositive_exact : atanP q11EdgeS002G031082P02AtanMagnitude = q11EdgeS002G031082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P02AtanMagnitude q11EdgeS002G031082P02AtanReduced q11EdgeS002G031082P02AtanShifted q11EdgeS002G031082P02AtanPositive
    q11EdgeS002G031082P02AtanReduced_exact q11EdgeS002G031082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02AtanMagnitude = N3.frac (15212971464998888869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (15212971464998888869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13642424886998888868 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P02AtanShifted.lo = N3.frac (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80ffb784ba84fa5d
  have hBridge24 : q11EdgeS002G031082P02AtanShifted.hi = N3.frac (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19bbf906f1dace8f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (237009308538871469828553480486559112470735641315492312754260601101972673319972309815736094081597261394711461285115522728229320007944739266395740083399733 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P02AtanShifted.hi) = N3.frac (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (237009308536722448375655683499057163897122168689431886758004445812587294120225049521230675464391195981989797453559424189559683495581691824177021808464843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P02AtanShifted.lo) = N3.frac (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P02AtanPositive.lo = N3.frac (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39ffbf7f80bd3e1e
  have hBridge46 : q11EdgeS002G031082P02AtanPositive.hi = N3.frac (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_794e26efea035602
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P02AtanShifted.hi) = q11EdgeS002G031082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P02AtanShifted.lo) = q11EdgeS002G031082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P02AtanValue_exact : atanI q11EdgeS002G031082P02AtanArgument = q11EdgeS002G031082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P02AtanArgument q11EdgeS002G031082P02AtanMagnitude q11EdgeS002G031082P02AtanPositive q11EdgeS002G031082P02AtanValue
    q11EdgeS002G031082P02AtanMagnitude_exact q11EdgeS002G031082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02AtanArgument = N3.frac (15212971464998888869) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (15212971464998888869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15212971464998888869 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P02AtanPositive.lo = N3.frac (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39ffbf7f80bd3e1e
  have hBridge10 : q11EdgeS002G031082P02AtanPositive.hi = N3.frac (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_794e26efea035602
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1613998883953 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27599866662323815839790023076284174328230840210306094785108321993572360102945994321500684254328008022837759845878448328479816667541189495043119328411384978296052645888 rfl
  have hInt13 : (64505676638518928060144860603664577415933384625651764143289668797314143314769503086173221306734278436185489516774158921687488458779113781756672368779351273010626196063 : Int) * 1099511627776 < ((1613998883953 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16343621915483643554767491678726193247533410832301288180657529645904161764284112665474062124576678177441741439235227086621887727606792008588705977188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P02AtanPositive.lo) = N3.frac (1613998883953) 1099511627776 := root129_rdn_cert (1613998883953 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1613998883955 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28724624705973447206275087411905002617018269681627810949227481829002632540120908267500452227640120403684876146564822445934114632114840129079491652906226466087675887615 rfl
  have hInt17 : (64505676638559917391665271501057664940521785614688283456988195162874649162698980467053278679124438702655734339205869901110166568849302051757800364688022889818336103841 : Int) * 1099511627776 ≤ (1613998883955 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15218863871834012188282427343105364958745981360979572016538369810473889327109198719474294151264565796594625138548852969167589763033141374552333652693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G031082P02AtanPositive.hi) = N3.frac (1613998883955) 1099511627776 := root129_rup_cert (1613998883955 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P02AtanValue.lo = N3.frac (1613998883953) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P02AtanValue.hi = N3.frac (1613998883955) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613998883953 : Int) * 1099511627776 = (1613998883953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P02AtanPositive.lo) = q11EdgeS002G031082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613998883955 : Int) * 1099511627776 = (1613998883955 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P02AtanPositive.hi) = q11EdgeS002G031082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P02 : EV := ⟨⟨((-431248186759 : Rat) / 1099511627776), ((-431248186755 : Rat) / 1099511627776)⟩, ⟨((1408881607503 : Rat) / 2199023255552), ((1408881607505 : Rat) / 2199023255552)⟩, ⟨((1613998883953 : Rat) / 1099511627776), ((1613998883955 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P02AtU_exact : edge q11EdgeS002G031082P02U q11EdgeS002G031082Y = q11EdgeS002G031082P02 := by
  refine q11Edge082_exact q11EdgeS002G031082P02U q11EdgeS002G031082Y q11EdgeS002G031082P02LogArgument q11EdgeS002G031082P02AtanArgument q11EdgeS002G031082P02LogValue q11EdgeS002G031082P02AtanValue q11EdgeS002G031082P02
    q11EdgeS002G031082P02LogArgument_exact q11EdgeS002G031082P02AtanArgument_exact q11EdgeS002G031082P02LogValue_exact q11EdgeS002G031082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P02U = N3.frac (15212971464998888869) (8058795039989405000) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (8058795039989405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8058795039989404999 rfl
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (15212971464998888869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15212971464998888869 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P02LogValue.lo = N3.frac (1408881607503) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G031082P02LogValue.hi = N3.frac (1408881607505) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1408881607503 : Int) * (2199023255552 : Int) = (1408881607503 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) = N3.frac (1408881607503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1408881607505 : Int) * (2199023255552 : Int) = (1408881607505 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) = N3.frac (1408881607505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P02AtanValue.lo = N3.frac (1613998883953) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P02AtanValue.hi = N3.frac (1613998883955) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1408881607503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-790141648049 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) - (1 : Rat)) = N3.frac (-790141648049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (478958856882805713802362880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15212971464998888869 : Int) * (-790141648049 : Int) * (478958856882805713802362880000 : Int) = (-324875739056125188402850315313 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) - (1 : Rat))) = N3.frac (-324875739056125188402850315313) (478958856882805713802362880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1613998883953 : Int) * (13844904456768602664599552 : Int) = (3960719412637817598178125 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.lo) = N3.frac (3960719412637817598178125) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (478958856882805713802362880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-324875739056125188402850315313 : Int) * 13844904456768602664599552 + (3960719412637817598178125 : Int) * 478958856882805713802362880000) * (17721477704663811410687426560000 : Int) = (-6950681496900225445237461666581 : Int) * 478958856882805713802362880000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.lo)) = N3.frac (-6950681496900225445237461666581) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1408881607505 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-790141648047 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) - (1 : Rat)) = N3.frac (-790141648047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15212971464998888869 : Int) * (-790141648047 : Int) * (17721477704663811410687426560000 : Int) = (-12020402345046206027975463888843 : Int) * 8058795039989405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) - (1 : Rat))) = N3.frac (-12020402345046206027975463888843) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1613998883955 : Int) * (13844904456768602664599552 : Int) = (3960719412642725556234375 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.hi) = N3.frac (3960719412642725556234375) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17721477704663811410687426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12020402345046206027975463888843 : Int) * 13844904456768602664599552 + (3960719412642725556234375 : Int) * 17721477704663811410687426560000) * (17721477704663811410687426560000 : Int) = (-6950681496863517315995463888843 : Int) * 17721477704663811410687426560000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.hi)) = N3.frac (-6950681496863517315995463888843) (17721477704663811410687426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-431248186759 : Int) * 17721477704663811410687426560000 ≤ (-6950681496900225445237461666581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17022810990470753843099828486144 rfl
  have hInt80 : (-6950681496900225445237461666581 : Int) * 1099511627776 < ((-431248186759 : Int)+1) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698666714193057567587598073855 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.lo))) = N3.frac (-431248186759) 1099511627776 := root129_rdn_cert (-431248186759 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17721477704663811410687426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-431248186755 : Int)-1) * 17721477704663811410687426560000 < (-6950681496863517315995463888843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4219392811960081233920584056831 rfl
  have hInt84 : (-6950681496863517315995463888843 : Int) * 1099511627776 ≤ (-431248186755 : Int) * 17721477704663811410687426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13502084892703730176766842503168 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.hi))) = N3.frac (-431248186755) 1099511627776 := root129_rup_cert (-431248186755 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P02.g.lo = N3.frac (-431248186759) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-431248186759 : Int) * 1099511627776 = (-431248186759 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.lo))) = q11EdgeS002G031082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P02.g.hi = N3.frac (-431248186755) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-431248186755 : Int) * 1099511627776 = (-431248186755 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P02AtanValue.hi))) = q11EdgeS002G031082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P02.l.lo = N3.frac (1408881607503) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1408881607503 : Int) * 2199023255552 = (1408881607503 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.lo) = q11EdgeS002G031082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P02.l.hi = N3.frac (1408881607505) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1408881607505 : Int) * 2199023255552 = (1408881607505 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P02LogValue.hi) = q11EdgeS002G031082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P02.a.lo = N3.frac (1613998883953) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1613998883953 : Int) * 1099511627776 = (1613998883953 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P02AtanValue.lo = q11EdgeS002G031082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P02.a.hi = N3.frac (1613998883955) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1613998883955 : Int) * 1099511627776 = (1613998883955 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P02AtanValue.hi = q11EdgeS002G031082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P02_exact : edge (q11EdgeS002G031082X - pinnedEdge 2) q11EdgeS002G031082Y = q11EdgeS002G031082P02 := by
  rw [q11EdgeS002G031082P02U_exact]
  exact q11EdgeS002G031082P02AtU_exact

end Li2Lean.P0.Q11Data
end
