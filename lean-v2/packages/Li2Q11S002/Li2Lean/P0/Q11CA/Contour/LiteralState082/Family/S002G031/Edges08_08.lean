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
def q11EdgeS002G031082P08U : Rat := ((9168875185006835119 : Rat) / 8058795039989405000)
def q11EdgeS002G031082P08LogArgument : Rat := ((86534888711901635014971290748851744161 : Rat) / 64944177496557835733102512254025000000)
def q11EdgeS002G031082P08AtanArgument : Rat := ((9168875185006835119 : Rat) / 1570546578000000000)
theorem q11EdgeS002G031082P08U_exact : q11EdgeS002G031082X - pinnedEdge 8 = q11EdgeS002G031082P08U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (40 : Int) * 8058795039989405000) * (8058795039989405000 : Int) = (9168875185006835119 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 8) = N3.frac (9168875185006835119) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P08U = N3.frac (9168875185006835119) (8058795039989405000) := rfl
  have hInt9 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9168875185006835119 : Int) * 8058795039989405000 = (9168875185006835119 : Int) * 8058795039989405000 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 8) = q11EdgeS002G031082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P08LogArgument_exact : q11EdgeS002G031082P08U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P08LogArgument := by
  have hBridge1 : q11EdgeS002G031082P08U = N3.frac (9168875185006835119) (8058795039989405000) := rfl
  have hInt2 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9168875185006835119 : Int) * (9168875185006835119 : Int) * (64944177496557835733102512254025000000 : Int) = (84068272158234124930971290748851744161 : Int) * 8058795039989405000 * 8058795039989405000 := rfl
  have hBridge6 : (q11EdgeS002G031082P08U * q11EdgeS002G031082P08U) = N3.frac (84068272158234124930971290748851744161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08U ^ 2) = (q11EdgeS002G031082P08U * q11EdgeS002G031082P08U) := pow_two q11EdgeS002G031082P08U
  have hBridge8 : (q11EdgeS002G031082P08U ^ 2) = N3.frac (84068272158234124930971290748851744161) (64944177496557835733102512254025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((84068272158234124930971290748851744161 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 64944177496557835733102512254025000000) * (64944177496557835733102512254025000000 : Int) = (86534888711901635014971290748851744161 : Int) * 64944177496557835733102512254025000000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P08U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P08LogArgument = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := rfl
  have hInt23 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86534888711901635014971290748851744161 : Int) * 64944177496557835733102512254025000000 = (86534888711901635014971290748851744161 : Int) * 64944177496557835733102512254025000000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P08U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P08AtanArgument_exact : q11EdgeS002G031082P08U / q11EdgeS002G031082Y = q11EdgeS002G031082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P08U = N3.frac (9168875185006835119) (8058795039989405000) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9168875185006835119 : Int) * 1611759007997881 * (1570546578000000000 : Int) = (9168875185006835119 : Int) * 8058795039989405000 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P08U / q11EdgeS002G031082Y) = N3.frac (9168875185006835119) (1570546578000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P08AtanArgument = N3.frac (9168875185006835119) (1570546578000000000) := rfl
  have hInt10 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9168875185006835119 : Int) * 1570546578000000000 = (9168875185006835119 : Int) * 1570546578000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P08U / q11EdgeS002G031082Y) = q11EdgeS002G031082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P08LogK : Int := 0
def q11EdgeS002G031082P08LogDown : Rat := ((732522298493 : Rat) / 549755813888)
def q11EdgeS002G031082P08LogUp : Rat := ((1465044596987 : Rat) / 1099511627776)
def q11EdgeS002G031082P08LogY : Rat := ((182766484605 : Rat) / 1282278112381)
theorem q11EdgeS002G031082P08LogK_exact : logRed q11EdgeS002G031082P08LogArgument = q11EdgeS002G031082P08LogK := by
  have hBridge1 : q11EdgeS002G031082P08LogArgument = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := rfl
  have hInt2 : (64944177496557835733102512254025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18456899943739000466356898378856174559 : Int) * 86534888711901635014971290748851744161 + (24592901845324174931539631740913866937 : Int) * 64944177496557835733102512254025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P08LogArgument.num = (86534888711901635014971290748851744161 : Int) ∧ q11EdgeS002G031082P08LogArgument.den = (64944177496557835733102512254025000000 : Nat) := N3.canonical hInt2 (-18456899943739000466356898378856174559) (24592901845324174931539631740913866937) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 86534888711901635014971290748851744161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (86534888711901635014971290748851744161 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 86534888711901635014971290748851744161 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64944177496557835733102512254025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64944177496557835733102512254025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64944177496557835733102512254025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129888354993115671466205024508050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86534888711901635014971290748851744161 : Int) * 1 * (129888354993115671466205024508050000000 : Int) = (86534888711901635014971290748851744161 : Int) * 64944177496557835733102512254025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P08LogArgument / pow2z (1 : Int)) = N3.frac (86534888711901635014971290748851744161) (129888354993115671466205024508050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (129888354993115671466205024508050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129888354993115671466205024508049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (86534888711901635014971290748851744161 : Int) * 3 ≤ (4 : Int) * 129888354993115671466205024508050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259948753836757780819906225785644767517 rfl
  have hBridge42 : (q11EdgeS002G031082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (129888354993115671466205024508050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129888354993115671466205024508049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (86534888711901635014971290748851744161 : Int) * 3 < (2 : Int) * 129888354993115671466205024508050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172043850526437887496176769544767516 rfl
  have hBridge46 : (q11EdgeS002G031082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 86534888711901635014971290748851744161 : Int) - (Nat.log2 64944177496557835733102512254025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G031082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS002G031082P08LogDown_exact : rdn (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK) = q11EdgeS002G031082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogArgument = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86534888711901635014971290748851744161 : Int) * 1 * (64944177496557835733102512254025000000 : Int) = (86534888711901635014971290748851744161 : Int) * 64944177496557835733102512254025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK) = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64944177496557835733102512254025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465044596986 : Int) * 64944177496557835733102512254025000000 ≤ (86534888711901635014971290748851744161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6149765863362096555568643989163415936 rfl
  have hInt18 : (86534888711901635014971290748851744161 : Int) * 1099511627776 < ((1465044596986 : Int)+1) * 64944177496557835733102512254025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58794411633195739177533868264861584063 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK)) = N3.frac (1465044596986) 1099511627776 := root129_rdn_cert (1465044596986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P08LogDown = N3.frac (732522298493) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465044596986 : Int) * 549755813888 = (732522298493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK)) = q11EdgeS002G031082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P08LogUp_exact : rup (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK) = q11EdgeS002G031082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogArgument = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := rfl
  have hInt10 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86534888711901635014971290748851744161 : Int) * 1 * (64944177496557835733102512254025000000 : Int) = (86534888711901635014971290748851744161 : Int) * 64944177496557835733102512254025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK) = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64944177496557835733102512254025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465044596987 : Int)-1) * 64944177496557835733102512254025000000 < (86534888711901635014971290748851744161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6149765863362096555568643989163415935 rfl
  have hInt18 : (86534888711901635014971290748851744161 : Int) * 1099511627776 ≤ (1465044596987 : Int) * 64944177496557835733102512254025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58794411633195739177533868264861584064 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK)) = N3.frac (1465044596987) 1099511627776 := root129_rup_cert (1465044596987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P08LogUp = N3.frac (1465044596987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465044596987 : Int) * 1099511627776 = (1465044596987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P08LogArgument / pow2z q11EdgeS002G031082P08LogK)) = q11EdgeS002G031082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P08LogY_exact : logCoordinate q11EdgeS002G031082P08LogDown = q11EdgeS002G031082P08LogY := by
  have hBridge1 : q11EdgeS002G031082P08LogDown = N3.frac (732522298493) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732522298493 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182766484605 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P08LogDown - (1 : Rat)) = N3.frac (182766484605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732522298493 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282278112381 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P08LogDown + (1 : Rat)) = N3.frac (1282278112381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182766484605 : Int) * 549755813888 * (1282278112381 : Int) = (182766484605 : Int) * 549755813888 * (1282278112381 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P08LogDown - (1 : Rat)) / (q11EdgeS002G031082P08LogDown + (1 : Rat))) = N3.frac (182766484605) (1282278112381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P08LogDown = ((q11EdgeS002G031082P08LogDown - (1 : Rat)) / (q11EdgeS002G031082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P08LogDown = N3.frac (182766484605) (1282278112381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt23 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182766484605 : Int) * 1282278112381 = (182766484605 : Int) * 1282278112381 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P08LogDown = q11EdgeS002G031082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P08LogH0 : Rat := ((133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236 : Rat) / 132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811)
def q11EdgeS002G031082P08LogH1 : Rat := ((81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491 : Rat) / 241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953)
def q11EdgeS002G031082P08LogH2 : Rat := ((49618387074479985075597594406381362846855981897007914413848522063041677216 : Rat) / 244487165102181004900846541498993650619391955748674819433527979174755415455)
def q11EdgeS002G031082P08LogH3 : Rat := ((4316626443319952437461396544936035417066844124833 : Rat) / 29738674130828681572443165713523883989709093323131)
def q11EdgeS002G031082P08LogH4 : Rat := ((18387241023459012438434996 : Rat) / 162779478591646666083426939)
def q11EdgeS002G031082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P08LogP1 : Rat := ((33403587894869702006025 : Rat) / 1644237157491380465489161)
def q11EdgeS002G031082P08LogP2 : Rat := ((1115799684250285690036444791701983909136300625 : Rat) / 2703515830075334688403924155774898544519008483921)
def q11EdgeS002G031082P08LogP3 : Rat := ((37271712825922278765457358725699788753710506232942745728709961265625 : Rat) / 4445221183676018270924482572708975465807126468157723989700508712268280281)
def q11EdgeS002G031082P08LogP4 : Rat := ((1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625 : Rat) / 7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241)
def q11EdgeS002G031082P08LogP5 : Rat := ((41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625 : Rat) / 12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801)
def q11EdgeS002G031082P08LogP6 : Rat := ((1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625 : Rat) / 19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961)
theorem q11EdgeS002G031082P08LogH6_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 6 0 = q11EdgeS002G031082P08LogH6 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P08LogH5_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 5 1 = q11EdgeS002G031082P08LogH5 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33403587894869702006025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1644237157491380465489161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH6)) = q11EdgeS002G031082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 5 0 q11EdgeS002G031082P08LogH6 q11EdgeS002G031082P08LogH5 q11EdgeS002G031082P08LogH6_exact hBridge32
theorem q11EdgeS002G031082P08LogH4_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 4 2 = q11EdgeS002G031082P08LogH4 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH4 = N3.frac (18387241023459012438434996) (162779478591646666083426939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18086608732405185120380771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33403587894869702006025 : Int) * (1 : Int) * (18086608732405185120380771 : Int) = (33403587894869702006025 : Int) * 1644237157491380465489161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH5) = N3.frac (33403587894869702006025) (18086608732405185120380771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18086608732405185120380771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162779478591646666083426939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18086608732405185120380771 + (33403587894869702006025 : Int) * 9) * (162779478591646666083426939 : Int) = (18387241023459012438434996 : Int) * 9 * 18086608732405185120380771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH5)) = N3.frac (18387241023459012438434996) (162779478591646666083426939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162779478591646666083426939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162779478591646666083426939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18387241023459012438434996 : Int) * 162779478591646666083426939 = (18387241023459012438434996 : Int) * 162779478591646666083426939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH5)) = q11EdgeS002G031082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 4 1 q11EdgeS002G031082P08LogH5 q11EdgeS002G031082P08LogH4 q11EdgeS002G031082P08LogH5_exact hBridge32
theorem q11EdgeS002G031082P08LogH3_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 3 3 = q11EdgeS002G031082P08LogH3 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH3 = N3.frac (4316626443319952437461396544936035417066844124833) (29738674130828681572443165713523883989709093323131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P08LogH4 = N3.frac (18387241023459012438434996) (162779478591646666083426939) := rfl
  have hInt19 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162779478591646666083426939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29738674130828681572443165713523883989709093323131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33403587894869702006025 : Int) * (18387241023459012438434996 : Int) * (29738674130828681572443165713523883989709093323131 : Int) = (68244424630140784255230014432623418536973650100 : Int) * 1644237157491380465489161 * 162779478591646666083426939 := rfl
  have hBridge23 : ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH4) = N3.frac (68244424630140784255230014432623418536973650100) (29738674130828681572443165713523883989709093323131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29738674130828681572443165713523883989709093323131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29738674130828681572443165713523883989709093323131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29738674130828681572443165713523883989709093323131 + (68244424630140784255230014432623418536973650100 : Int) * 7) * (29738674130828681572443165713523883989709093323131 : Int) = (4316626443319952437461396544936035417066844124833 : Int) * 7 * 29738674130828681572443165713523883989709093323131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH4)) = N3.frac (4316626443319952437461396544936035417066844124833) (29738674130828681572443165713523883989709093323131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29738674130828681572443165713523883989709093323131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29738674130828681572443165713523883989709093323131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4316626443319952437461396544936035417066844124833 : Int) * 29738674130828681572443165713523883989709093323131 = (4316626443319952437461396544936035417066844124833 : Int) * 29738674130828681572443165713523883989709093323131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH4)) = q11EdgeS002G031082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 3 2 q11EdgeS002G031082P08LogH4 q11EdgeS002G031082P08LogH3 q11EdgeS002G031082P08LogH4_exact hBridge32
theorem q11EdgeS002G031082P08LogH2_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 2 4 = q11EdgeS002G031082P08LogH2 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH2 = N3.frac (49618387074479985075597594406381362846855981897007914413848522063041677216) (244487165102181004900846541498993650619391955748674819433527979174755415455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P08LogH3 = N3.frac (4316626443319952437461396544936035417066844124833) (29738674130828681572443165713523883989709093323131) := rfl
  have hInt19 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29738674130828681572443165713523883989709093323131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48897433020436200980169308299798730123878391149734963886705595834951083091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33403587894869702006025 : Int) * (4316626443319952437461396544936035417066844124833 : Int) * (48897433020436200980169308299798730123878391149734963886705595834951083091 : Int) = (144190810808756819085657221316526544595518149454590105428585245618118825 : Int) * 1644237157491380465489161 * 29738674130828681572443165713523883989709093323131 := rfl
  have hBridge23 : ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH3) = N3.frac (144190810808756819085657221316526544595518149454590105428585245618118825) (48897433020436200980169308299798730123878391149734963886705595834951083091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48897433020436200980169308299798730123878391149734963886705595834951083091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (244487165102181004900846541498993650619391955748674819433527979174755415455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48897433020436200980169308299798730123878391149734963886705595834951083091 + (144190810808756819085657221316526544595518149454590105428585245618118825 : Int) * 5) * (244487165102181004900846541498993650619391955748674819433527979174755415455 : Int) = (49618387074479985075597594406381362846855981897007914413848522063041677216 : Int) * 5 * 48897433020436200980169308299798730123878391149734963886705595834951083091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH3)) = N3.frac (49618387074479985075597594406381362846855981897007914413848522063041677216) (244487165102181004900846541498993650619391955748674819433527979174755415455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (244487165102181004900846541498993650619391955748674819433527979174755415455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (244487165102181004900846541498993650619391955748674819433527979174755415455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49618387074479985075597594406381362846855981897007914413848522063041677216 : Int) * 244487165102181004900846541498993650619391955748674819433527979174755415455 = (49618387074479985075597594406381362846855981897007914413848522063041677216 : Int) * 244487165102181004900846541498993650619391955748674819433527979174755415455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH3)) = q11EdgeS002G031082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 2 3 q11EdgeS002G031082P08LogH3 q11EdgeS002G031082P08LogH2 q11EdgeS002G031082P08LogH3_exact hBridge32
theorem q11EdgeS002G031082P08LogH1_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 1 5 = q11EdgeS002G031082P08LogH1 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH1 = N3.frac (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491) (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P08LogH2 = N3.frac (49618387074479985075597594406381362846855981897007914413848522063041677216) (244487165102181004900846541498993650619391955748674819433527979174755415455) := rfl
  have hInt19 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244487165102181004900846541498993650619391955748674819433527979174755415455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80398976278147185398321209031696210689840122109692896397309607866254117764881734712729724070876651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33403587894869702006025 : Int) * (49618387074479985075597594406381362846855981897007914413848522063041677216 : Int) * (80398976278147185398321209031696210689840122109692896397309607866254117764881734712729724070876651 : Int) = (331486430768811783318186530686496379493870808637092155411343493129167289109708408258387147445280 : Int) * 1644237157491380465489161 * 244487165102181004900846541498993650619391955748674819433527979174755415455 := rfl
  have hBridge23 : ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH2) = N3.frac (331486430768811783318186530686496379493870808637092155411343493129167289109708408258387147445280) (80398976278147185398321209031696210689840122109692896397309607866254117764881734712729724070876651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80398976278147185398321209031696210689840122109692896397309607866254117764881734712729724070876651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80398976278147185398321209031696210689840122109692896397309607866254117764881734712729724070876651 + (331486430768811783318186530686496379493870808637092155411343493129167289109708408258387147445280 : Int) * 3) * (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 : Int) = (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491 : Int) * 3 * 80398976278147185398321209031696210689840122109692896397309607866254117764881734712729724070876651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH2)) = N3.frac (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491) (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491 : Int) * 241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 = (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491 : Int) * 241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH2)) = q11EdgeS002G031082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 1 4 q11EdgeS002G031082P08LogH2 q11EdgeS002G031082P08LogH1 q11EdgeS002G031082P08LogH2_exact hBridge32
theorem q11EdgeS002G031082P08LogH0_exact : hsum (q11EdgeS002G031082P08LogY ^ 2) 0 6 = q11EdgeS002G031082P08LogH0 := by
  have hBridge1 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt2 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge6 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge8 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P08LogH0 = N3.frac (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236) (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P08LogH1 = N3.frac (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491) (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953) := rfl
  have hInt19 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33403587894869702006025 : Int) * (81393435570453620748275768623755699828321734535604172863543638345641619632210859937504885513212491 : Int) * (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) = (906277593047687194769487263452676977710268285226936140425090687569324454689467680791210532629479682160420939688262419425 : Int) * 1644237157491380465489161 * 241196928834441556194963627095088632069520366329078689191928823598762353294645204138189172212629953 := rfl
  have hBridge23 : ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH1) = N3.frac (906277593047687194769487263452676977710268285226936140425090687569324454689467680791210532629479682160420939688262419425) (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 + (906277593047687194769487263452676977710268285226936140425090687569324454689467680791210532629479682160420939688262419425 : Int) * 1) * (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) = (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236 : Int) * 1 * 132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH1)) = N3.frac (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236) (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236 : Int) * 132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 = (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236 : Int) * 132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P08LogY ^ 2) * q11EdgeS002G031082P08LogH1)) = q11EdgeS002G031082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 0 5 q11EdgeS002G031082P08LogH1 q11EdgeS002G031082P08LogH0 q11EdgeS002G031082P08LogH1_exact hBridge32
theorem q11EdgeS002G031082P08LogP0_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P08LogP0 := by
  have hBridge1 : q11EdgeS002G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P08LogP1_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P08LogP1 := by
  have hBridge1 : q11EdgeS002G031082P08LogP1 = N3.frac (33403587894869702006025) (1644237157491380465489161) := rfl
  have hBridge2 : q11EdgeS002G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt4 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge8 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge10 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33403587894869702006025 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1 * 1644237157491380465489161 := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogP0 * (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33403587894869702006025 : Int) * 1644237157491380465489161 = (33403587894869702006025 : Int) * 1644237157491380465489161 := rfl
  have hBridge19 : (q11EdgeS002G031082P08LogP0 * (q11EdgeS002G031082P08LogY ^ 2)) = q11EdgeS002G031082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 0 q11EdgeS002G031082P08LogP0 q11EdgeS002G031082P08LogP1 q11EdgeS002G031082P08LogP0_exact hBridge19
theorem q11EdgeS002G031082P08LogP2_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P08LogP2 := by
  have hBridge1 : q11EdgeS002G031082P08LogP2 = N3.frac (1115799684250285690036444791701983909136300625) (2703515830075334688403924155774898544519008483921) := rfl
  have hBridge2 : q11EdgeS002G031082P08LogP1 = N3.frac (33403587894869702006025) (1644237157491380465489161) := rfl
  have hBridge3 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt4 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge8 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge10 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge9.trans hBridge8
  have hInt11 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2703515830075334688403924155774898544519008483921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33403587894869702006025 : Int) * (33403587894869702006025 : Int) * (2703515830075334688403924155774898544519008483921 : Int) = (1115799684250285690036444791701983909136300625 : Int) * 1644237157491380465489161 * 1644237157491380465489161 := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogP1 * (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (1115799684250285690036444791701983909136300625) (2703515830075334688403924155774898544519008483921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2703515830075334688403924155774898544519008483921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2703515830075334688403924155774898544519008483921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1115799684250285690036444791701983909136300625 : Int) * 2703515830075334688403924155774898544519008483921 = (1115799684250285690036444791701983909136300625 : Int) * 2703515830075334688403924155774898544519008483921 := rfl
  have hBridge19 : (q11EdgeS002G031082P08LogP1 * (q11EdgeS002G031082P08LogY ^ 2)) = q11EdgeS002G031082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 1 q11EdgeS002G031082P08LogP1 q11EdgeS002G031082P08LogP2 q11EdgeS002G031082P08LogP1_exact hBridge19
theorem q11EdgeS002G031082P08LogP3_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P08LogP3 := by
  have hBridge1 : q11EdgeS002G031082P08LogP3 = N3.frac (37271712825922278765457358725699788753710506232942745728709961265625) (4445221183676018270924482572708975465807126468157723989700508712268280281) := rfl
  have hBridge2 : q11EdgeS002G031082P08LogP2 = N3.frac (1115799684250285690036444791701983909136300625) (2703515830075334688403924155774898544519008483921) := rfl
  have hBridge3 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt4 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge8 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge10 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge9.trans hBridge8
  have hInt11 : (2703515830075334688403924155774898544519008483921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4445221183676018270924482572708975465807126468157723989700508712268280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1115799684250285690036444791701983909136300625 : Int) * (33403587894869702006025 : Int) * (4445221183676018270924482572708975465807126468157723989700508712268280281 : Int) = (37271712825922278765457358725699788753710506232942745728709961265625 : Int) * 2703515830075334688403924155774898544519008483921 * 1644237157491380465489161 := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogP2 * (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (37271712825922278765457358725699788753710506232942745728709961265625) (4445221183676018270924482572708975465807126468157723989700508712268280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4445221183676018270924482572708975465807126468157723989700508712268280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4445221183676018270924482572708975465807126468157723989700508712268280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37271712825922278765457358725699788753710506232942745728709961265625 : Int) * 4445221183676018270924482572708975465807126468157723989700508712268280281 = (37271712825922278765457358725699788753710506232942745728709961265625 : Int) * 4445221183676018270924482572708975465807126468157723989700508712268280281 := rfl
  have hBridge19 : (q11EdgeS002G031082P08LogP2 * (q11EdgeS002G031082P08LogY ^ 2)) = q11EdgeS002G031082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 2 q11EdgeS002G031082P08LogP2 q11EdgeS002G031082P08LogP3 q11EdgeS002G031082P08LogP2_exact hBridge19
theorem q11EdgeS002G031082P08LogP4_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P08LogP4 := by
  have hBridge1 : q11EdgeS002G031082P08LogP4 = N3.frac (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625) (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241) := rfl
  have hBridge2 : q11EdgeS002G031082P08LogP3 = N3.frac (37271712825922278765457358725699788753710506232942745728709961265625) (4445221183676018270924482572708975465807126468157723989700508712268280281) := rfl
  have hBridge3 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt4 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge8 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge10 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge9.trans hBridge8
  have hInt11 : (4445221183676018270924482572708975465807126468157723989700508712268280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37271712825922278765457358725699788753710506232942745728709961265625 : Int) * (33403587894869702006025 : Int) * (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 : Int) = (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625 : Int) * 4445221183676018270924482572708975465807126468157723989700508712268280281 * 1644237157491380465489161 := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogP3 * (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625) (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625 : Int) * 7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 = (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625 : Int) * 7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 := rfl
  have hBridge19 : (q11EdgeS002G031082P08LogP3 * (q11EdgeS002G031082P08LogY ^ 2)) = q11EdgeS002G031082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 3 q11EdgeS002G031082P08LogP3 q11EdgeS002G031082P08LogP4 q11EdgeS002G031082P08LogP3_exact hBridge19
theorem q11EdgeS002G031082P08LogP5_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P08LogP5 := by
  have hBridge1 : q11EdgeS002G031082P08LogP5 = N3.frac (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625) (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801) := rfl
  have hBridge2 : q11EdgeS002G031082P08LogP4 = N3.frac (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625) (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241) := rfl
  have hBridge3 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt4 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge8 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge10 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge9.trans hBridge8
  have hInt11 : (7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1245008935373037243767417020766058255652140757584358607151564842268870722091864110375390625 : Int) * (33403587894869702006025 : Int) * (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 : Int) = (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625 : Int) * 7308997843467925945301928093790564608167283828153899672482691624204919796807430428429974915534241 * 1644237157491380465489161 := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogP4 * (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625) (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625 : Int) * 12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 = (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625 : Int) * 12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 := rfl
  have hBridge19 : (q11EdgeS002G031082P08LogP4 * (q11EdgeS002G031082P08LogY ^ 2)) = q11EdgeS002G031082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 4 q11EdgeS002G031082P08LogP4 q11EdgeS002G031082P08LogP5 q11EdgeS002G031082P08LogP4_exact hBridge19
theorem q11EdgeS002G031082P08LogP6_exact : (q11EdgeS002G031082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P08LogP6 := by
  have hBridge1 : q11EdgeS002G031082P08LogP6 = N3.frac (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625) (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961) := rfl
  have hBridge2 : q11EdgeS002G031082P08LogP5 = N3.frac (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625) (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801) := rfl
  have hBridge3 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hInt4 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge8 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge10 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge9.trans hBridge8
  have hInt11 : (12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41587765402631402018533398219112209666093576032401548965059493102171160400057929932643162577896272992355478515625 : Int) * (33403587894869702006025 : Int) * (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 : Int) = (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625 : Int) * 12017725838254332339572323113249267420211001440076313655507132045181892144560391746747637380802525327727623025659709861801 * 1644237157491380465489161 := rfl
  have hBridge15 : (q11EdgeS002G031082P08LogP5 * (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625) (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625 : Int) * 19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 = (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625 : Int) * 19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 := rfl
  have hBridge19 : (q11EdgeS002G031082P08LogP5 * (q11EdgeS002G031082P08LogY ^ 2)) = q11EdgeS002G031082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08LogY ^ 2) 5 q11EdgeS002G031082P08LogP5 q11EdgeS002G031082P08LogP6 q11EdgeS002G031082P08LogP5_exact hBridge19
def q11EdgeS002G031082P08LogPositive : QI := ⟨((78895340617 : Rat) / 274877906944), ((157790681257 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082P08LogPositive_exact : logPos q11EdgeS002G031082P08LogArgument q11EdgeS002G031082P08LogK = q11EdgeS002G031082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P08LogArgument q11EdgeS002G031082P08LogK q11EdgeS002G031082P08LogDown q11EdgeS002G031082P08LogUp q11EdgeS002G031082P08LogY q11EdgeS002G031082P08LogH0 q11EdgeS002G031082P08LogP6 q11EdgeS002G031082P08LogPositive
    q11EdgeS002G031082P08LogDown_exact q11EdgeS002G031082P08LogUp_exact q11EdgeS002G031082P08LogY_exact q11EdgeS002G031082P08LogH0_exact q11EdgeS002G031082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P08LogDown = N3.frac (732522298493) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P08LogUp = N3.frac (1465044596987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P08LogY = N3.frac (182766484605) (1282278112381) := rfl
  have hBridge7 : q11EdgeS002G031082P08LogH0 = N3.frac (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236) (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811) := rfl
  have hBridge8 : q11EdgeS002G031082P08LogP6 = N3.frac (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625) (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732522298493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732522298492 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282278112381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282278112380 rfl
  have hInt15 : (0 : Int) * 1282278112381 ≤ (182766484605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182766484605 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G031082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182766484605 : Int) * (133101261813845342930065041509194618600031284126066386351003543184570138044853776895015221721457258287164274221945070899236 : Int) * (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) = (24326449718206239244478678000638904226311464342745093080228671201743190808517492614358904221995379594906517993691122153660849900261780 : Int) * 1282278112381 * 132194984220797655735295554245741941622321015840839450210578452497000813590164309214224011188827778605003853282256808479811 := rfl
  have hBridge21 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0) = N3.frac (24326449718206239244478678000638904226311464342745093080228671201743190808517492614358904221995379594906517993691122153660849900261780) (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24326449718206239244478678000638904226311464342745093080228671201743190808517492614358904221995379594906517993691122153660849900261780 : Int) * (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) = (48652899436412478488957356001277808452622928685490186160457342403486381617034985228717808443990759189813035987382244307321699800523560 : Int) * 1 * 169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) = N3.frac (48652899436412478488957356001277808452622928685490186160457342403486381617034985228717808443990759189813035987382244307321699800523560) (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25337804436899142194049098878802844039058455016248063357083616266501966547233184599114735915684701179991052900609170948144026967195719187208794682117401876141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182766484605 : Int) * (1389180576978019299207295006535794496889535209868268911256855000310690582439735173679571804097518428139661215634930928998687851806640625 : Int) * (25337804436899142194049098878802844039058455016248063357083616266501966547233184599114735915684701179991052900609170948144026967195719187208794682117401876141 : Int) = (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * 1282278112381 * 19759991371802020965474086553664277989416671180206741014249526502151583906872014930405751343901992704344308171622280280142486110268590453173438961 := rfl
  have hBridge31 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) = N3.frac (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125) (25337804436899142194049098878802844039058455016248063357083616266501966547233184599114735915684701179991052900609170948144026967195719187208794682117401876141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282278112381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182766484605 : Int) * (182766484605 : Int) * (1644237157491380465489161 : Int) = (33403587894869702006025 : Int) * 1282278112381 * 1282278112381 := rfl
  have hBridge36 : (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) = N3.frac (33403587894869702006025) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G031082P08LogY ^ 2) = (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogY) := pow_two q11EdgeS002G031082P08LogY
  have hBridge38 : (q11EdgeS002G031082P08LogY ^ 2) = N3.frac (33403587894869702006025) (1644237157491380465489161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1644237157491380465489161 - (33403587894869702006025 : Int) * 1) * (1644237157491380465489161 : Int) = (1610833569596510763483136 : Int) * 1 * 1644237157491380465489161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2)) = N3.frac (1610833569596510763483136) (1644237157491380465489161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25337804436899142194049098878802844039058455016248063357083616266501966547233184599114735915684701179991052900609170948144026967195719187208794682117401876141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1644237157491380465489161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24823052915979680835301502537437020294990657318045693514096949531821788801564704238873325595943495821951765464856386358435782578097533719588030296126564335616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1610833569596510763483136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * 1644237157491380465489161 * (24823052915979680835301502537437020294990657318045693514096949531821788801564704238873325595943495821951765464856386358435782578097533719588030296126564335616 : Int) = (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * 25337804436899142194049098878802844039058455016248063357083616266501966547233184599114735915684701179991052900609170948144026967195719187208794682117401876141 * (1610833569596510763483136 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))) = N3.frac (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125) (24823052915979680835301502537437020294990657318045693514096949531821788801564704238873325595943495821951765464856386358435782578097533719588030296126564335616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24823052915979680835301502537437020294990657318045693514096949531821788801564704238873325595943495821951765464856386358435782578097533719588030296126564335616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * (12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 : Int) = (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * 1 * 24823052915979680835301502537437020294990657318045693514096949531821788801564704238873325595943495821951765464856386358435782578097533719588030296126564335616 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2)))) = N3.frac (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125) (12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G031082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G031082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G031082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465044596987 : Int) * 549755813888 - (732522298493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G031082P08LogUp - q11EdgeS002G031082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465044596986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732522298493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1465044596986 : Int) = (1 : Int) * 1099511627776 * (732522298493 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G031082P08LogUp - q11EdgeS002G031082P08LogDown) / q11EdgeS002G031082P08LogDown) = N3.frac (1) (1465044596986) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((48652899436412478488957356001277808452622928685490186160457342403486381617034985228717808443990759189813035987382244307321699800523560 : Int) * 12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 - (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * 169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991) * (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) = (39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705 : Int) * 169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 * 12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) = N3.frac (39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705) (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G031082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705 : Int) * 1 + (0 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) * (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) = (39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogK : Rat) * L2.lo)) = N3.frac (39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705) (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((48652899436412478488957356001277808452622928685490186160457342403486381617034985228717808443990759189813035987382244307321699800523560 : Int) * 12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 + (253895650535818181671962971515717659297204957319994414047226100615001100552390341960584461336581177715291190357257188935077031332418905225830078125 : Int) * 169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991) * (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) = (39185861837981041890386774800702352416804251887147225977203276947040708341734557301963942749114416714112722370838670554380978278304215266414144622435146201455 : Int) * 169510734832880498118404661895371167110311689008418009746498371025966279314217142166851970422896307705721718388003731577177483227639991 * 12411526457989840417650751268718510147495328659022846757048474765910894400782352119436662797971747910975882732428193179217891289048766859794015148063282167808 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) = N3.frac (39185861837981041890386774800702352416804251887147225977203276947040708341734557301963942749114416714112722370838670554380978278304215266414144622435146201455) (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465044596986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((39185861837981041890386774800702352416804251887147225977203276947040708341734557301963942749114416714112722370838670554380978278304215266414144622435146201455 : Int) * 1465044596986 + (1 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) * (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) = (39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 * 1465044596986 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogUp - q11EdgeS002G031082P08LogDown) / q11EdgeS002G031082P08LogDown)) = N3.frac (39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463) (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G031082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463 : Int) * 1 + (0 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) * (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Int) = (39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogUp - q11EdgeS002G031082P08LogDown) / q11EdgeS002G031082P08LogDown)) + ((q11EdgeS002G031082P08LogK : Rat) * L2.hi)) = N3.frac (39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463) (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315581362468 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 ≤ (39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21723671652860573030781352384814391777150233354943142253369817495900053043493370722402224950277158297008816629385173615400986603763501349787165185780530282496 rfl
  have hInt114 : (39185861832395337578598774803919167043458463382608716916163399838001734128204533089811355225981558564707936461102264366521320121732520577100928707466884482705 : Int) * 1099511627776 < ((315581362468 : Int)+1) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114803119385027671563376911571089219845298381894308172074163404929119785365112502591401065827412068723725893427324951355995817575772934107947001442915573563391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogK : Rat) * L2.lo))) = N3.frac (315581362468) 1099511627776 := root129_rdn_cert (315581362468 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315581362514 : Int)-1) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 < (39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122027867097994331465767936030857826049119012200128375885926305538271146265363108752513201319081651749677681152561923482139565954241866165190181171185523359743 rfl
  have hInt118 : (39185861838074231402377577970608878824296675123821803836871459733672211670256003591429973332595915823007378234031659683667813205133007559591783314864808196463 : Int) * 1099511627776 ≤ (315581362514 : Int) * 136526791037888244594158263955903611622448615249251314327533222425019838408605873313803290777689227020734710056710124971396804179536435457734166628696103845888 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14498923939893913128390327925045785573329603049122938441606916886748692143242764561290089458607575271057028904148201489257238225294569292543985457510580486144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogUp - q11EdgeS002G031082P08LogDown) / q11EdgeS002G031082P08LogDown)) + ((q11EdgeS002G031082P08LogK : Rat) * L2.hi))) = N3.frac (315581362514) 1099511627776 := root129_rup_cert (315581362514 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G031082P08LogPositive.lo = N3.frac (78895340617) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G031082P08LogPositive.hi = N3.frac (157790681257) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315581362468 : Int) * 274877906944 = (78895340617 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogK : Rat) * L2.lo))) = q11EdgeS002G031082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315581362514 : Int) * 549755813888 = (157790681257 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P08LogY * q11EdgeS002G031082P08LogP6) / ((1 : Rat) - (q11EdgeS002G031082P08LogY ^ 2))))) + ((q11EdgeS002G031082P08LogUp - q11EdgeS002G031082P08LogDown) / q11EdgeS002G031082P08LogDown)) + ((q11EdgeS002G031082P08LogK : Rat) * L2.hi))) = q11EdgeS002G031082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G031082P08LogValue : QI := ⟨((78895340617 : Rat) / 274877906944), ((157790681257 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082P08LogValue_exact : logI q11EdgeS002G031082P08LogArgument = q11EdgeS002G031082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P08LogArgument q11EdgeS002G031082P08LogK q11EdgeS002G031082P08LogPositive q11EdgeS002G031082P08LogValue q11EdgeS002G031082P08LogK_exact q11EdgeS002G031082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P08LogArgument = N3.frac (86534888711901635014971290748851744161) (64944177496557835733102512254025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt7 : (0 : Int) * 64944177496557835733102512254025000000 < (86534888711901635014971290748851744161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86534888711901635014971290748851744160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P08LogPositive.lo = N3.frac (78895340617) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G031082P08LogPositive.hi = N3.frac (157790681257) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G031082P08LogValue.lo = N3.frac (78895340617) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G031082P08LogValue.hi = N3.frac (157790681257) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (78895340617 : Int) * 274877906944 = (78895340617 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G031082P08LogPositive.lo = q11EdgeS002G031082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157790681257 : Int) * 549755813888 = (157790681257 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G031082P08LogPositive.hi = q11EdgeS002G031082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P08AtanMagnitude : Rat := ((9168875185006835119 : Rat) / 1570546578000000000)
def q11EdgeS002G031082P08AtanReduced : Rat := ((1570546578000000000 : Rat) / 9168875185006835119)
def q11EdgeS002G031082P08AtanRatio : Rat := ((-2886688873006835119 : Rat) / 38246047318027340476)
def q11EdgeS002G031082P08AtanDown : Rat := ((-82987607981 : Rat) / 1099511627776)
def q11EdgeS002G031082P08AtanUp : Rat := ((-20746901995 : Rat) / 274877906944)
def q11EdgeS002G031082P08AtanIndex : Nat := 1
theorem q11EdgeS002G031082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P08AtanArgument = q11EdgeS002G031082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P08AtanArgument = N3.frac (9168875185006835119) (1570546578000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (0 : Int) * 1570546578000000000 ≤ (9168875185006835119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9168875185006835119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P08AtanMagnitude = N3.frac (9168875185006835119) (1570546578000000000) := rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9168875185006835119 : Int) * 1570546578000000000 = (9168875185006835119 : Int) * 1570546578000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P08AtanArgument = q11EdgeS002G031082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P08AtanMagnitude = q11EdgeS002G031082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P08AtanMagnitude = N3.frac (9168875185006835119) (1570546578000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt5 : (1 : Int) * 1570546578000000000 < (9168875185006835119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7598328607006835118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1570546578000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1570546578000000000 * (9168875185006835119 : Int) = (1570546578000000000 : Int) * 1 * (9168875185006835119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P08AtanMagnitude) = N3.frac (1570546578000000000) (9168875185006835119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P08AtanReduced = N3.frac (1570546578000000000) (9168875185006835119) := rfl
  have hInt14 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1570546578000000000 : Int) * 9168875185006835119 = (1570546578000000000 : Int) * 9168875185006835119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P08AtanMagnitude) = q11EdgeS002G031082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P08AtanIndex_exact : atIdx q11EdgeS002G031082P08AtanReduced = q11EdgeS002G031082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P08AtanReduced = N3.frac (1570546578000000000) (9168875185006835119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9168875185006835119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9168875185006835118 rfl
  have hInt12 : (1 : Int) * 9168875185006835119 ≤ (1570546578000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3395497438993164881 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G031082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9168875185006835119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9168875185006835118 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1570546578000000000 : Int) * 8 < (3 : Int) * 9168875185006835119 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14942252931020505356 rfl
  have hBridge25 : q11EdgeS002G031082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G031082P08AtanIndex]
theorem q11EdgeS002G031082P08AtanRatio_exact : (q11EdgeS002G031082P08AtanReduced - (q11EdgeS002G031082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P08AtanReduced * ((q11EdgeS002G031082P08AtanIndex : Rat) / 4)) = q11EdgeS002G031082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P08AtanReduced = N3.frac (1570546578000000000) (9168875185006835119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G031082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G031082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36675500740027340476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1570546578000000000 : Int) * 4 - (1 : Int) * 9168875185006835119) * (36675500740027340476 : Int) = (-2886688873006835119 : Int) * 9168875185006835119 * 4 := rfl
  have hBridge16 : (q11EdgeS002G031082P08AtanReduced - ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2886688873006835119) (36675500740027340476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1570546578000000000 : Int) * (1 : Int) * (9168875185006835119 : Int) = (392636644500000000 : Int) * 9168875185006835119 * 4 := rfl
  have hBridge22 : (q11EdgeS002G031082P08AtanReduced * ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (392636644500000000) (9168875185006835119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9168875185006835119 + (392636644500000000 : Int) * 1) * (9168875185006835119 : Int) = (9561511829506835119 : Int) * 1 * 9168875185006835119 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P08AtanReduced * ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9561511829506835119) (9168875185006835119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36675500740027340476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9168875185006835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38246047318027340476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9561511829506835119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2886688873006835119 : Int) * 9168875185006835119 * (38246047318027340476 : Int) = (-2886688873006835119 : Int) * 36675500740027340476 * (9561511829506835119 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P08AtanReduced - ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P08AtanReduced * ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2886688873006835119) (38246047318027340476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P08AtanRatio = N3.frac (-2886688873006835119) (38246047318027340476) := rfl
  have hInt35 : (38246047318027340476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38246047318027340476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2886688873006835119 : Int) * 38246047318027340476 = (-2886688873006835119 : Int) * 38246047318027340476 := rfl
  have hBridge38 : ((q11EdgeS002G031082P08AtanReduced - ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P08AtanReduced * ((q11EdgeS002G031082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P08AtanDown_exact : rdn q11EdgeS002G031082P08AtanRatio = q11EdgeS002G031082P08AtanDown := by
  have hBridge1 : q11EdgeS002G031082P08AtanRatio = N3.frac (-2886688873006835119) (38246047318027340476) := rfl
  have hInt2 : 0 < (38246047318027340476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-82987607981 : Int) * 38246047318027340476 ≤ (-2886688873006835119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8617136396569273612 rfl
  have hInt4 : (-2886688873006835119 : Int) * 1099511627776 < ((-82987607981 : Int)+1) * 38246047318027340476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29628910921458066863 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P08AtanRatio) = N3.frac (-82987607981) 1099511627776 := root129_rdn_cert (-82987607981 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82987607981 : Int) * 1099511627776 = (-82987607981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P08AtanRatio) = q11EdgeS002G031082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P08AtanUp_exact : rup q11EdgeS002G031082P08AtanRatio = q11EdgeS002G031082P08AtanUp := by
  have hBridge1 : q11EdgeS002G031082P08AtanRatio = N3.frac (-2886688873006835119) (38246047318027340476) := rfl
  have hInt2 : 0 < (38246047318027340476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-82987607980 : Int)-1) * 38246047318027340476 < (-2886688873006835119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8617136396569273611 rfl
  have hInt4 : (-2886688873006835119 : Int) * 1099511627776 ≤ (-82987607980 : Int) * 38246047318027340476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29628910921458066864 rfl
  have hBridge5 : (rup q11EdgeS002G031082P08AtanRatio) = N3.frac (-82987607980) 1099511627776 := root129_rup_cert (-82987607980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P08AtanUp = N3.frac (-20746901995) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-82987607980 : Int) * 274877906944 = (-20746901995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P08AtanRatio) = q11EdgeS002G031082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P08AtanH0 : Rat := ((8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G031082P08AtanH1 : Rat := ((2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G031082P08AtanH2 : Rat := ((1219464675741079258696472091277964165375761555840975935859326276680744996893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G031082P08AtanH3 : Rat := ((144050563330273002034977863174999104624964847254575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G031082P08AtanH4 : Rat := ((13236201528055247707700687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G031082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P08AtanP1 : Rat := ((6886943078408134896361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082P08AtanP2 : Rat := ((47429984965233717682933846771943604211042321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082P08AtanP3 : Rat := ((326647606665318254646876906312616588238295821083214598853119893881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082P08AtanP4 : Rat := ((2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082P08AtanP5 : Rat := ((15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082P08AtanP6 : Rat := ((106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082P08AtanH6_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 6 0 = q11EdgeS002G031082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P08AtanH5_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 5 1 = q11EdgeS002G031082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6886943078408134896361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH6)) = q11EdgeS002G031082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P08AtanDown ^ 2) 5 0 q11EdgeS002G031082P08AtanH6 q11EdgeS002G031082P08AtanH5 q11EdgeS002G031082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcd5cd760d544b9e : q11EdgeS002G031082P08AtanH4 = N3.frac (13236201528055247707700687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanH4_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 4 2 = q11EdgeS002G031082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH4 = N3.frac (13236201528055247707700687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcd5cd760d544b9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6886943078408134896361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6886943078408134896361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH5) = N3.frac (-6886943078408134896361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6886943078408134896361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236201528055247707700687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH5)) = N3.frac (13236201528055247707700687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236201528055247707700687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236201528055247707700687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH5)) = q11EdgeS002G031082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P08AtanDown ^ 2) 4 1 q11EdgeS002G031082P08AtanH5 q11EdgeS002G031082P08AtanH4 q11EdgeS002G031082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebfbebdf6638a94c : q11EdgeS002G031082P08AtanH3 = N3.frac (144050563330273002034977863174999104624964847254575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanH3_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 3 3 = q11EdgeS002G031082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH3 = N3.frac (144050563330273002034977863174999104624964847254575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebfbebdf6638a94c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P08AtanH4 = N3.frac (13236201528055247707700687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fcd5cd760d544b9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6886943078408134896361 : Int) * (13236201528055247707700687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-91156966498055266740990751987559188710353500007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH4) = N3.frac (-91156966498055266740990751987559188710353500007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-91156966498055266740990751987559188710353500007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144050563330273002034977863174999104624964847254575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH4)) = N3.frac (144050563330273002034977863174999104624964847254575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144050563330273002034977863174999104624964847254575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144050563330273002034977863174999104624964847254575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH4)) = q11EdgeS002G031082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P08AtanDown ^ 2) 3 2 q11EdgeS002G031082P08AtanH4 q11EdgeS002G031082P08AtanH3 q11EdgeS002G031082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf28a79ea4660a44 : q11EdgeS002G031082P08AtanH2 = N3.frac (1219464675741079258696472091277964165375761555840975935859326276680744996893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanH2_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 2 4 = q11EdgeS002G031082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH2 = N3.frac (1219464675741079258696472091277964165375761555840975935859326276680744996893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf28a79ea4660a44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P08AtanH3 = N3.frac (144050563330273002034977863174999104624964847254575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebfbebdf6638a94c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6886943078408134896361 : Int) * (144050563330273002034977863174999104624964847254575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-992068030068216340950615347375673218536956938765600423789364163008101575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH3) = N3.frac (-992068030068216340950615347375673218536956938765600423789364163008101575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-992068030068216340950615347375673218536956938765600423789364163008101575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219464675741079258696472091277964165375761555840975935859326276680744996893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH3)) = N3.frac (1219464675741079258696472091277964165375761555840975935859326276680744996893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219464675741079258696472091277964165375761555840975935859326276680744996893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219464675741079258696472091277964165375761555840975935859326276680744996893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH3)) = q11EdgeS002G031082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P08AtanDown ^ 2) 2 3 q11EdgeS002G031082P08AtanH3 q11EdgeS002G031082P08AtanH2 q11EdgeS002G031082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b64ac5adb177439 : q11EdgeS002G031082P08AtanH1 = N3.frac (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanH1_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 1 5 = q11EdgeS002G031082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH1 = N3.frac (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b64ac5adb177439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P08AtanH2 = N3.frac (1219464675741079258696472091277964165375761555840975935859326276680744996893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf28a79ea4660a44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6886943078408134896361 : Int) * (1219464675741079258696472091277964165375761555840975935859326276680744996893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8398383807958246409978525626165330827596709152656227997445563910709010685643757727045193822006373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH2) = N3.frac (-8398383807958246409978525626165330827596709152656227997445563910709010685643757727045193822006373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8398383807958246409978525626165330827596709152656227997445563910709010685643757727045193822006373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH2)) = N3.frac (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH2)) = q11EdgeS002G031082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P08AtanDown ^ 2) 1 4 q11EdgeS002G031082P08AtanH2 q11EdgeS002G031082P08AtanH1 q11EdgeS002G031082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_969a6c4c89f9ccaf : q11EdgeS002G031082P08AtanH0 = N3.frac (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanH0_exact : hsum (-q11EdgeS002G031082P08AtanDown ^ 2) 0 6 = q11EdgeS002G031082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge8 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (-6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P08AtanH0 = N3.frac (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_969a6c4c89f9ccaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P08AtanH1 = N3.frac (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b64ac5adb177439
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6886943078408134896361 : Int) * (2458666642680692898756271544999667361538527014169277721291387493123954772590996077549476016589738907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16932697216922764978729991541373384200667494636930116163343911258075279594668661442642392562532128444271643951464494417427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH1) = N3.frac (-16932697216922764978729991541373384200667494636930116163343911258075279594668661442642392562532128444271643951464494417427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16932697216922764978729991541373384200667494636930116163343911258075279594668661442642392562532128444271643951464494417427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH1)) = N3.frac (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P08AtanDown ^ 2)) * q11EdgeS002G031082P08AtanH1)) = q11EdgeS002G031082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P08AtanDown ^ 2) 0 5 q11EdgeS002G031082P08AtanH1 q11EdgeS002G031082P08AtanH0 q11EdgeS002G031082P08AtanH1_exact hBridge33
theorem q11EdgeS002G031082P08AtanP0_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b80678d3334732f3 : q11EdgeS002G031082P08AtanP1 = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanP1_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP1 = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b80678d3334732f3
  have hBridge2 : q11EdgeS002G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge10 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6886943078408134896361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08AtanP0 * (q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6886943078408134896361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6886943078408134896361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P08AtanP0 * (q11EdgeS002G031082P08AtanDown ^ 2)) = q11EdgeS002G031082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08AtanDown ^ 2) 0 q11EdgeS002G031082P08AtanP0 q11EdgeS002G031082P08AtanP1 q11EdgeS002G031082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_df3ac0e261b161f6 : q11EdgeS002G031082P08AtanP2 = N3.frac (47429984965233717682933846771943604211042321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanP2_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP2 = N3.frac (47429984965233717682933846771943604211042321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df3ac0e261b161f6
  have hBridge2 : q11EdgeS002G031082P08AtanP1 = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b80678d3334732f3
  have hBridge3 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge10 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6886943078408134896361 : Int) * (6886943078408134896361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47429984965233717682933846771943604211042321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08AtanP1 * (q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (47429984965233717682933846771943604211042321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47429984965233717682933846771943604211042321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47429984965233717682933846771943604211042321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P08AtanP1 * (q11EdgeS002G031082P08AtanDown ^ 2)) = q11EdgeS002G031082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08AtanDown ^ 2) 1 q11EdgeS002G031082P08AtanP1 q11EdgeS002G031082P08AtanP2 q11EdgeS002G031082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a08fa6d254c1e21e : q11EdgeS002G031082P08AtanP3 = N3.frac (326647606665318254646876906312616588238295821083214598853119893881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanP3_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP3 = N3.frac (326647606665318254646876906312616588238295821083214598853119893881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a08fa6d254c1e21e
  have hBridge2 : q11EdgeS002G031082P08AtanP2 = N3.frac (47429984965233717682933846771943604211042321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df3ac0e261b161f6
  have hBridge3 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge10 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47429984965233717682933846771943604211042321 : Int) * (6886943078408134896361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (326647606665318254646876906312616588238295821083214598853119893881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08AtanP2 * (q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (326647606665318254646876906312616588238295821083214598853119893881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326647606665318254646876906312616588238295821083214598853119893881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (326647606665318254646876906312616588238295821083214598853119893881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P08AtanP2 * (q11EdgeS002G031082P08AtanDown ^ 2)) = q11EdgeS002G031082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08AtanDown ^ 2) 2 q11EdgeS002G031082P08AtanP2 q11EdgeS002G031082P08AtanP3 q11EdgeS002G031082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_290e1d0988c8c49f : q11EdgeS002G031082P08AtanP4 = N3.frac (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanP4_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP4 = N3.frac (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_290e1d0988c8c49f
  have hBridge2 : q11EdgeS002G031082P08AtanP3 = N3.frac (326647606665318254646876906312616588238295821083214598853119893881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a08fa6d254c1e21e
  have hBridge3 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge10 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326647606665318254646876906312616588238295821083214598853119893881 : Int) * (6886943078408134896361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08AtanP3 * (q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P08AtanP3 * (q11EdgeS002G031082P08AtanDown ^ 2)) = q11EdgeS002G031082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08AtanDown ^ 2) 3 q11EdgeS002G031082P08AtanP3 q11EdgeS002G031082P08AtanP4 q11EdgeS002G031082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9bcab2df43dddc5 : q11EdgeS002G031082P08AtanP5 = N3.frac (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanP5_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP5 = N3.frac (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9bcab2df43dddc5
  have hBridge2 : q11EdgeS002G031082P08AtanP4 = N3.frac (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_290e1d0988c8c49f
  have hBridge3 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge10 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2249603473802296503600268602921113829245931697432737520069097980927487783068629253067041 : Int) * (6886943078408134896361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08AtanP4 * (q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P08AtanP4 * (q11EdgeS002G031082P08AtanDown ^ 2)) = q11EdgeS002G031082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08AtanDown ^ 2) 4 q11EdgeS002G031082P08AtanP4 q11EdgeS002G031082P08AtanP5 q11EdgeS002G031082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f3a231bf1b11ba4 : q11EdgeS002G031082P08AtanP6 = N3.frac (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanP6_exact : (q11EdgeS002G031082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P08AtanP6 = N3.frac (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f3a231bf1b11ba4
  have hBridge2 : q11EdgeS002G031082P08AtanP5 = N3.frac (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9bcab2df43dddc5
  have hBridge3 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-82987607981 : Int) * (-82987607981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6886943078408134896361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P08AtanDown ^ 2) = (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanDown) := pow_two q11EdgeS002G031082P08AtanDown
  have hBridge10 : (q11EdgeS002G031082P08AtanDown ^ 2) = N3.frac (6886943078408134896361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15492891073065621926607117795928983756000314317853154218543355558974255469538656414357176935643047619919937801 : Int) * (6886943078408134896361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P08AtanP5 * (q11EdgeS002G031082P08AtanDown ^ 2)) = N3.frac (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P08AtanP5 * (q11EdgeS002G031082P08AtanDown ^ 2)) = q11EdgeS002G031082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P08AtanDown ^ 2) 5 q11EdgeS002G031082P08AtanP5 q11EdgeS002G031082P08AtanP6 q11EdgeS002G031082P08AtanP5_exact hBridge19
def q11EdgeS002G031082P08AtanSeries : QI := ⟨((-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629 : Rat) / (45045 * 2 ^ 520)), ((-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G031082P08AtanShifted : QI := ⟨((2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G031082P08AtanPositive : QI := ⟨((20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G031082P08AtanValue : QI := ⟨((770291247757 : Rat) / 549755813888), ((385145623879 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_aa6015ea91e2d64f : q11EdgeS002G031082P08AtanSeries.lo = N3.frac (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_395820ceccb8d6cf : q11EdgeS002G031082P08AtanSeries.hi = N3.frac (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanSeries_exact : atser q11EdgeS002G031082P08AtanRatio = q11EdgeS002G031082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P08AtanRatio q11EdgeS002G031082P08AtanDown q11EdgeS002G031082P08AtanUp q11EdgeS002G031082P08AtanH0 q11EdgeS002G031082P08AtanP6 q11EdgeS002G031082P08AtanSeries
    q11EdgeS002G031082P08AtanDown_exact q11EdgeS002G031082P08AtanUp_exact q11EdgeS002G031082P08AtanH0_exact q11EdgeS002G031082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P08AtanDown = N3.frac (-82987607981) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P08AtanUp = N3.frac (-20746901995) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082P08AtanH0 = N3.frac (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_969a6c4c89f9ccaf
  have hBridge7 : q11EdgeS002G031082P08AtanP6 = N3.frac (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f3a231bf1b11ba4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-82987607981 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82987607980 rfl
  have hBridge11 : q11EdgeS002G031082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-82987607981 : Int) * (8930563130354215498179029939449062760351763077516329355794890759155268730693686077949078756553145457481132846934105570130413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-741126072111407837433675955969860987473937863939115255704788664963496928133515082428715556328927370017915156405150030792851217089626153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanH0) = N3.frac (-741126072111407837433675955969860987473937863939115255704788664963496928133515082428715556328927370017915156405150030792851217089626153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G031082P08AtanDown) = N3.frac (82987607981) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-82987607981) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (82987607981 : Int) * (106698658940180466659649813613771536427967200190134313061864083318772711851590020625804756444704992565897205360033703011528701242161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) = N3.frac (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) / (13 : Rat)) = N3.frac (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-741126072111407837433675955969860987473937863939115255704788664963496928133515082428715556328927370017915156405150030792851217089626153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanH0) - (((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) / (13 : Rat))) = N3.frac (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-741126072111407837433675955969860987473937863939115255704788664963496928133515082428715556328927370017915156405150030792851217089626153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8854666480226117496544659282919389207980203054105015036114704347562231269180025283225989420478361226252196587961928910468522982214524817286941 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11647563774145677625759316581350329166447347171062308815792434725116879636318357973404017177068367166937708268964391533493362653868248619547576014738237083621499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanH0) + (((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) / (13 : Rat))) = N3.frac (-11647563774145677625759316581350329166447347171062308815792434725116879636318357973404017177068367166937708268964391533493362653868248619547576014738237083621499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20746901995 : Int) * 1099511627776 - (-82987607981 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G031082P08AtanUp - q11EdgeS002G031082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11647563774145677625759316581350329166447347171062308815792434725116879636318357973404017177068367166937708268964391533493362653868248619547576014738237083621499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanH0) + (((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P08AtanUp - q11EdgeS002G031082P08AtanDown)) = N3.frac (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G031082P08AtanSeries.lo = N3.frac (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa6015ea91e2d64f
  have hBridge53 : q11EdgeS002G031082P08AtanSeries.hi = N3.frac (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_395820ceccb8d6cf
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanH0) - (((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) / (13 : Rat))) = q11EdgeS002G031082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G031082P08AtanDown * q11EdgeS002G031082P08AtanH0) + (((-q11EdgeS002G031082P08AtanDown) * q11EdgeS002G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P08AtanUp - q11EdgeS002G031082P08AtanDown)) = q11EdgeS002G031082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e3093ff408182845 : q11EdgeS002G031082P08AtanShifted.lo = N3.frac (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8deea30a458c6890 : q11EdgeS002G031082P08AtanShifted.hi = N3.frac (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanShifted_exact : atanS q11EdgeS002G031082P08AtanReduced = q11EdgeS002G031082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P08AtanReduced q11EdgeS002G031082P08AtanRatio q11EdgeS002G031082P08AtanIndex q11EdgeS002G031082P08AtanSeries q11EdgeS002G031082P08AtanShifted
    q11EdgeS002G031082P08AtanIndex_exact q11EdgeS002G031082P08AtanRatio_exact q11EdgeS002G031082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G031082P08AtanSeries.lo = N3.frac (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa6015ea91e2d64f
  have hBridge9 : q11EdgeS002G031082P08AtanSeries.hi = N3.frac (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_395820ceccb8d6cf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11647563774145738988598024548344580220936177802429520118599599672871079911219486579666712594643579923044392184007689461215717230035598166411842761395220882122629 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G031082P08AtanSeries.lo) = N3.frac (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11647563774005058462310332711287745119231313994819863212456091099626428911072033103428880834710047978525213273123497129380998892539923165483102473926615242643579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G031082P08AtanSeries.hi) = N3.frac (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G031082P08AtanShifted.lo = N3.frac (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3093ff408182845
  have hBridge21 : q11EdgeS002G031082P08AtanShifted.hi = N3.frac (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8deea30a458c6890
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G031082P08AtanSeries.lo) = q11EdgeS002G031082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G031082P08AtanSeries.hi) = q11EdgeS002G031082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G031082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_395df3a1192db87e : q11EdgeS002G031082P08AtanPositive.lo = N3.frac (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bd11b219d682e22 : q11EdgeS002G031082P08AtanPositive.hi = N3.frac (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P08AtanPositive_exact : atanP q11EdgeS002G031082P08AtanMagnitude = q11EdgeS002G031082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P08AtanMagnitude q11EdgeS002G031082P08AtanReduced q11EdgeS002G031082P08AtanShifted q11EdgeS002G031082P08AtanPositive
    q11EdgeS002G031082P08AtanReduced_exact q11EdgeS002G031082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P08AtanMagnitude = N3.frac (9168875185006835119) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (1 : Int) * 1570546578000000000 < (9168875185006835119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7598328607006835118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P08AtanShifted.lo = N3.frac (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3093ff408182845
  have hBridge24 : q11EdgeS002G031082P08AtanShifted.hi = N3.frac (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8deea30a458c6890
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2501409204415252425929877992649874601636708228961968154903326604473792345882985287819707254149055856325185355649793330000611958474086765490275476371605871299423040276385660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P08AtanShifted.hi) = N3.frac (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2501409204401836085426479417090504711775007834416958707460755890825987495084032509694245241607315499747594450470026908466677303299611643402890065355327330144600938959516565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P08AtanShifted.lo) = N3.frac (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P08AtanPositive.lo = N3.frac (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_395df3a1192db87e
  have hBridge46 : q11EdgeS002G031082P08AtanPositive.hi = N3.frac (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bd11b219d682e22
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P08AtanShifted.hi) = q11EdgeS002G031082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P08AtanShifted.lo) = q11EdgeS002G031082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P08AtanValue_exact : atanI q11EdgeS002G031082P08AtanArgument = q11EdgeS002G031082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P08AtanArgument q11EdgeS002G031082P08AtanMagnitude q11EdgeS002G031082P08AtanPositive q11EdgeS002G031082P08AtanValue
    q11EdgeS002G031082P08AtanMagnitude_exact q11EdgeS002G031082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P08AtanArgument = N3.frac (9168875185006835119) (1570546578000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570546578000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570546577999999999 rfl
  have hInt7 : (0 : Int) * 1570546578000000000 ≤ (9168875185006835119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9168875185006835119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P08AtanPositive.lo = N3.frac (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_395df3a1192db87e
  have hBridge10 : q11EdgeS002G031082P08AtanPositive.hi = N3.frac (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bd11b219d682e22
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1540582495514 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 633050724106894277359592377849181979852320105927641081495544496462280416318256768863347367205542972203851235949043378655447790290806664152133938915080208072957197164899991552 rfl
  have hInt13 : (20659963774045244504043090635215523855292724584969958402984455722198824808301716364788898693550831495161491470348059764409617256985645329916828295607009072844061879455760351627 : Int) * 1099511627776 < ((1540582495514 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14111937269161276776114820611510738401307543990473344262731941471126754269586599763608342763676492303682317832703550961205571341820134088856584413611263983927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P08AtanPositive.lo) = N3.frac (1540582495514) 1099511627776 := root129_rdn_cert (1540582495514 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1540582495516 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 639485197588999047367009144689584755583245597520104055715882695228042830617593126752392288309627377355835671666795539493610919227296631314533097142346893213317128443444330495 rfl
  have hInt17 : (20659963774058660844620214150741234600421797044461767452332825756328634585821806572752305879522096134401440826182236362322982757503383423703518802283842317763927572535261167221 : Int) * 1099511627776 ≤ (1540582495516 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14105502795679172006107403844670335625576618498880881288511603272360991855287263405719297842572407898530333396985798800367408212883644121694185255383997298786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G031082P08AtanPositive.hi) = N3.frac (1540582495516) 1099511627776 := root129_rup_cert (1540582495516 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P08AtanValue.lo = N3.frac (770291247757) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G031082P08AtanValue.hi = N3.frac (385145623879) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1540582495514 : Int) * 549755813888 = (770291247757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P08AtanPositive.lo) = q11EdgeS002G031082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1540582495516 : Int) * 274877906944 = (385145623879 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P08AtanPositive.hi) = q11EdgeS002G031082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P08 : EV := ⟨⟨((-12050043657 : Rat) / 17179869184), ((-192800698505 : Rat) / 274877906944)⟩, ⟨((78895340617 : Rat) / 549755813888), ((157790681257 : Rat) / 1099511627776)⟩, ⟨((770291247757 : Rat) / 549755813888), ((385145623879 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G031082P08AtU_exact : edge q11EdgeS002G031082P08U q11EdgeS002G031082Y = q11EdgeS002G031082P08 := by
  refine q11Edge082_exact q11EdgeS002G031082P08U q11EdgeS002G031082Y q11EdgeS002G031082P08LogArgument q11EdgeS002G031082P08AtanArgument q11EdgeS002G031082P08LogValue q11EdgeS002G031082P08AtanValue q11EdgeS002G031082P08
    q11EdgeS002G031082P08LogArgument_exact q11EdgeS002G031082P08AtanArgument_exact q11EdgeS002G031082P08LogValue_exact q11EdgeS002G031082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P08U = N3.frac (9168875185006835119) (8058795039989405000) := rfl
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
  have hInt18 : (0 : Int) * 8058795039989405000 ≤ (9168875185006835119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9168875185006835119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P08LogValue.lo = N3.frac (78895340617) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G031082P08LogValue.hi = N3.frac (157790681257) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (78895340617 : Int) * (549755813888 : Int) = (78895340617 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) = N3.frac (78895340617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157790681257 : Int) * (1099511627776 : Int) = (157790681257 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) = N3.frac (157790681257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P08AtanValue.lo = N3.frac (770291247757) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G031082P08AtanValue.hi = N3.frac (385145623879) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((78895340617 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470860473271 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470860473271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9168875185006835119 : Int) * (-470860473271 : Int) * (4430369426165952852671856640000 : Int) = (-4317260908975046067502203604249 : Int) * 8058795039989405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) - (1 : Rat))) = N3.frac (-4317260908975046067502203604249) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (770291247757 : Int) * (6922452228384301332299776 : Int) = (1890278567543916446165625 : Int) * 1611759007997881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.lo) = N3.frac (1890278567543916446165625) (6922452228384301332299776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4317260908975046067502203604249 : Int) * 6922452228384301332299776 + (1890278567543916446165625 : Int) * 4430369426165952852671856640000) * (4430369426165952852671856640000 : Int) = (-3107482625746939541956203604249 : Int) * 4430369426165952852671856640000 * 6922452228384301332299776 := rfl
  have hBridge57 : ((q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.lo)) = N3.frac (-3107482625746939541956203604249) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157790681257 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941720946519 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941720946519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9168875185006835119 : Int) * (-941720946519 : Int) * (8860738852331905705343713280000 : Int) = (-8634521817739208005749250000761 : Int) * 8058795039989405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) - (1 : Rat))) = N3.frac (-8634521817739208005749250000761) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3461226114192150666149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (385145623879 : Int) * (3461226114192150666149888 : Int) = (945139283773185212596875 : Int) * 1611759007997881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.hi) = N3.frac (945139283773185212596875) (3461226114192150666149888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3461226114192150666149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8860738852331905705343713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8634521817739208005749250000761 : Int) * 3461226114192150666149888 + (945139283773185212596875 : Int) * 8860738852331905705343713280000) * (8860738852331905705343713280000 : Int) = (-6214965251279853861501250000761 : Int) * 8860738852331905705343713280000 * 3461226114192150666149888 := rfl
  have hBridge77 : ((q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.hi)) = N3.frac (-6214965251279853861501250000761) (8860738852331905705343713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4430369426165952852671856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-771202794048 : Int) * 4430369426165952852671856640000 ≤ (-3107482625746939541956203604249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3361176482246670654605178699776 rfl
  have hInt80 : (-3107482625746939541956203604249 : Int) * 1099511627776 < ((-771202794048 : Int)+1) * 4430369426165952852671856640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069192943919282198066677940223 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.lo))) = N3.frac (-771202794048) 1099511627776 := root129_rdn_cert (-771202794048 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8860738852331905705343713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-771202794020 : Int)-1) * 8860738852331905705343713280000 < (-6214965251279853861501250000761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2805624629943784287673950142463 rfl
  have hInt84 : (-6214965251279853861501250000761 : Int) * 1099511627776 ≤ (-771202794020 : Int) * 8860738852331905705343713280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6055114222388121417669763137536 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.hi))) = N3.frac (-771202794020) 1099511627776 := root129_rup_cert (-771202794020 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P08.g.lo = N3.frac (-12050043657) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-771202794048 : Int) * 17179869184 = (-12050043657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.lo))) = q11EdgeS002G031082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P08.g.hi = N3.frac (-192800698505) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-771202794020 : Int) * 274877906944 = (-192800698505 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P08AtanValue.hi))) = q11EdgeS002G031082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P08.l.lo = N3.frac (78895340617) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (78895340617 : Int) * 549755813888 = (78895340617 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.lo) = q11EdgeS002G031082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P08.l.hi = N3.frac (157790681257) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157790681257 : Int) * 1099511627776 = (157790681257 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P08LogValue.hi) = q11EdgeS002G031082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P08.a.lo = N3.frac (770291247757) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (770291247757 : Int) * 549755813888 = (770291247757 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G031082P08AtanValue.lo = q11EdgeS002G031082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P08.a.hi = N3.frac (385145623879) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (385145623879 : Int) * 274877906944 = (385145623879 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G031082P08AtanValue.hi = q11EdgeS002G031082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P08_exact : edge (q11EdgeS002G031082X - pinnedEdge 8) q11EdgeS002G031082Y = q11EdgeS002G031082P08 := by
  rw [q11EdgeS002G031082P08U_exact]
  exact q11EdgeS002G031082P08AtU_exact

end Li2Lean.P0.Q11Data
end
