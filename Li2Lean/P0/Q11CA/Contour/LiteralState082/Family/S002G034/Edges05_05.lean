/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P05U : Rat := ((238039436298606627893 : Rat) / 157461289213220222500)
def q11EdgeS002G034082P05LogArgument : Rat := ((57655292258834679045103157417628565619449 : Rat) / 24794057600689383196896468282949506250000)
def q11EdgeS002G034082P05AtanArgument : Rat := ((18310725869123586761 : Rat) / 2423405381250000000)
theorem q11EdgeS002G034082P05U_exact : q11EdgeS002G034082X - pinnedEdge 5 = q11EdgeS002G034082P05U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (28 : Int) * 314922578426440445000) * (157461289213220222500 : Int) = (238039436298606627893 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 5) = N3.frac (238039436298606627893) (157461289213220222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P05U = N3.frac (238039436298606627893) (157461289213220222500) := rfl
  have hInt9 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238039436298606627893 : Int) * 157461289213220222500 = (238039436298606627893 : Int) * 157461289213220222500 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 5) = q11EdgeS002G034082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P05LogArgument_exact : q11EdgeS002G034082P05U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P05LogArgument := by
  have hBridge1 : q11EdgeS002G034082P05U = N3.frac (238039436298606627893) (157461289213220222500) := rfl
  have hInt2 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238039436298606627893 : Int) * (238039436298606627893 : Int) * (24794057600689383196896468282949506250000 : Int) = (56662773233358402668189094917628565619449 : Int) * 157461289213220222500 * 157461289213220222500 := rfl
  have hBridge6 : (q11EdgeS002G034082P05U * q11EdgeS002G034082P05U) = N3.frac (56662773233358402668189094917628565619449) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05U ^ 2) = (q11EdgeS002G034082P05U * q11EdgeS002G034082P05U) := pow_two q11EdgeS002G034082P05U
  have hBridge8 : (q11EdgeS002G034082P05U ^ 2) = N3.frac (56662773233358402668189094917628565619449) (24794057600689383196896468282949506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((56662773233358402668189094917628565619449 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 24794057600689383196896468282949506250000) * (24794057600689383196896468282949506250000 : Int) = (57655292258834679045103157417628565619449 : Int) * 24794057600689383196896468282949506250000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P05U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (57655292258834679045103157417628565619449) (24794057600689383196896468282949506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P05LogArgument = N3.frac (57655292258834679045103157417628565619449) (24794057600689383196896468282949506250000) := rfl
  have hInt23 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57655292258834679045103157417628565619449 : Int) * 24794057600689383196896468282949506250000 = (57655292258834679045103157417628565619449 : Int) * 24794057600689383196896468282949506250000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P05U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P05AtanArgument_exact : q11EdgeS002G034082P05U / q11EdgeS002G034082Y = q11EdgeS002G034082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P05U = N3.frac (238039436298606627893) (157461289213220222500) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2423405381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238039436298606627893 : Int) * 62984515685288089 * (2423405381250000000 : Int) = (18310725869123586761 : Int) * 157461289213220222500 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P05U / q11EdgeS002G034082Y) = N3.frac (18310725869123586761) (2423405381250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P05AtanArgument = N3.frac (18310725869123586761) (2423405381250000000) := rfl
  have hInt10 : (2423405381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2423405381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18310725869123586761 : Int) * 2423405381250000000 = (18310725869123586761 : Int) * 2423405381250000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P05U / q11EdgeS002G034082Y) = q11EdgeS002G034082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P05LogK : Int := 1
def q11EdgeS002G034082P05LogDown : Rat := ((1278384225413 : Rat) / 1099511627776)
def q11EdgeS002G034082P05LogUp : Rat := ((639192112707 : Rat) / 549755813888)
def q11EdgeS002G034082P05LogY : Rat := ((178872597637 : Rat) / 2377895853189)
theorem q11EdgeS002G034082P05LogK_exact : logRed q11EdgeS002G034082P05LogArgument = q11EdgeS002G034082P05LogK := by
  have hBridge1 : q11EdgeS002G034082P05LogArgument = N3.frac (57655292258834679045103157417628565619449) (24794057600689383196896468282949506250000) := rfl
  have hInt2 : (24794057600689383196896468282949506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8200957918403715781842128567416413703049 : Int) * 57655292258834679045103157417628565619449 + (-19070239861620068795764722966403076348260 : Int) * 24794057600689383196896468282949506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P05LogArgument.num = (57655292258834679045103157417628565619449 : Int) ∧ q11EdgeS002G034082P05LogArgument.den = (24794057600689383196896468282949506250000 : Nat) := N3.canonical hInt2 (8200957918403715781842128567416413703049) (-19070239861620068795764722966403076348260) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57655292258834679045103157417628565619449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57655292258834679045103157417628565619449 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57655292258834679045103157417628565619449 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24794057600689383196896468282949506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24794057600689383196896468282949506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24794057600689383196896468282949506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49588115201378766393792936565899012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57655292258834679045103157417628565619449 : Int) * 1 * (49588115201378766393792936565899012500000 : Int) = (57655292258834679045103157417628565619449 : Int) * 24794057600689383196896468282949506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P05LogArgument / pow2z (1 : Int)) = N3.frac (57655292258834679045103157417628565619449) (49588115201378766393792936565899012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49588115201378766393792936565899012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49588115201378766393792936565899012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57655292258834679045103157417628565619449 : Int) * 3 ≤ (4 : Int) * 49588115201378766393792936565899012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25386584029011028439862274010710353141653 rfl
  have hBridge42 : (q11EdgeS002G034082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49588115201378766393792936565899012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49588115201378766393792936565899012499999 rfl
  have hInt45 : (2 : Int) * 49588115201378766393792936565899012500000 ≤ (57655292258834679045103157417628565619449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73789646373746504347723599121087671858347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57655292258834679045103157417628565619449 : Int) - (Nat.log2 24794057600689383196896468282949506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G034082P05LogDown_exact : rdn (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK) = q11EdgeS002G034082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogArgument = N3.frac (57655292258834679045103157417628565619449) (24794057600689383196896468282949506250000) := rfl
  have hInt10 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49588115201378766393792936565899012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57655292258834679045103157417628565619449 : Int) * 1 * (49588115201378766393792936565899012500000 : Int) = (57655292258834679045103157417628565619449 : Int) * 24794057600689383196896468282949506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK) = N3.frac (57655292258834679045103157417628565619449) (49588115201378766393792936565899012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49588115201378766393792936565899012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278384225413 : Int) * 49588115201378766393792936565899012500000 ≤ (57655292258834679045103157417628565619449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7125087805431391186499497202295091715424 rfl
  have hInt18 : (57655292258834679045103157417628565619449 : Int) * 1099511627776 < ((1278384225413 : Int)+1) * 49588115201378766393792936565899012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42463027395947375207293439363603920784575 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK)) = N3.frac (1278384225413) 1099511627776 := root129_rdn_cert (1278384225413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P05LogDown = N3.frac (1278384225413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278384225413 : Int) * 1099511627776 = (1278384225413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK)) = q11EdgeS002G034082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P05LogUp_exact : rup (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK) = q11EdgeS002G034082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogArgument = N3.frac (57655292258834679045103157417628565619449) (24794057600689383196896468282949506250000) := rfl
  have hInt10 : (24794057600689383196896468282949506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49588115201378766393792936565899012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57655292258834679045103157417628565619449 : Int) * 1 * (49588115201378766393792936565899012500000 : Int) = (57655292258834679045103157417628565619449 : Int) * 24794057600689383196896468282949506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK) = N3.frac (57655292258834679045103157417628565619449) (49588115201378766393792936565899012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49588115201378766393792936565899012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278384225414 : Int)-1) * 49588115201378766393792936565899012500000 < (57655292258834679045103157417628565619449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7125087805431391186499497202295091715423 rfl
  have hInt18 : (57655292258834679045103157417628565619449 : Int) * 1099511627776 ≤ (1278384225414 : Int) * 49588115201378766393792936565899012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42463027395947375207293439363603920784576 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK)) = N3.frac (1278384225414) 1099511627776 := root129_rup_cert (1278384225414 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P05LogUp = N3.frac (639192112707) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278384225414 : Int) * 549755813888 = (639192112707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P05LogArgument / pow2z q11EdgeS002G034082P05LogK)) = q11EdgeS002G034082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P05LogY_exact : logCoordinate q11EdgeS002G034082P05LogDown = q11EdgeS002G034082P05LogY := by
  have hBridge1 : q11EdgeS002G034082P05LogDown = N3.frac (1278384225413) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278384225413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178872597637 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P05LogDown - (1 : Rat)) = N3.frac (178872597637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278384225413 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377895853189 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P05LogDown + (1 : Rat)) = N3.frac (2377895853189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178872597637 : Int) * 1099511627776 * (2377895853189 : Int) = (178872597637 : Int) * 1099511627776 * (2377895853189 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P05LogDown - (1 : Rat)) / (q11EdgeS002G034082P05LogDown + (1 : Rat))) = N3.frac (178872597637) (2377895853189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P05LogDown = ((q11EdgeS002G034082P05LogDown - (1 : Rat)) / (q11EdgeS002G034082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P05LogDown = N3.frac (178872597637) (2377895853189) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt23 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178872597637 : Int) * 2377895853189 = (178872597637 : Int) * 2377895853189 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P05LogDown = q11EdgeS002G034082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P05LogH0 : Rat := ((743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244 : Rat) / 741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795)
def q11EdgeS002G034082P05LogH1 : Rat := ((43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721 : Rat) / 131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395)
def q11EdgeS002G034082P05LogH2 : Rat := ((4658927662633316573585861666006822118399732557051356413856113689235143208224 : Rat) / 23200452311995784797639788921492962178416117679552366088201540092456226852995)
def q11EdgeS002G034082P05LogH3 : Rat := ((117749405180238361669566721964269338794154999215725 : Rat) / 820617527009270839212256744581254948166080768657919)
def q11EdgeS002G034082P05LogH4 : Rat := ((2314304971496908797704476 : Rat) / 20732758524915954885388977)
def q11EdgeS002G034082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P05LogP1 : Rat := ((31995406185408097983769 : Rat) / 5654388688613442241469721)
def q11EdgeS002G034082P05LogP2 : Rat := ((1023706016969250775733103928386886322987445361 : Rat) / 31972111441919643086191821217451491486990159817841)
def q11EdgeS002G034082P05LogP3 : Rat := ((32753889827377453586204346281204798637447238653679936353524152345609 : Rat) / 180782745288278842579011342245399705286359358541966488998973039681477092361)
def q11EdgeS002G034082P05LogP4 : Rat := ((1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321 : Rat) / 1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281)
def q11EdgeS002G034082P05LogP5 : Rat := ((33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849 : Rat) / 5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601)
def q11EdgeS002G034082P05LogP6 : Rat := ((1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881 : Rat) / 32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321)
theorem q11EdgeS002G034082P05LogH6_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 6 0 = q11EdgeS002G034082P05LogH6 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P05LogH5_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 5 1 = q11EdgeS002G034082P05LogH5 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31995406185408097983769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5654388688613442241469721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH6)) = q11EdgeS002G034082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 5 0 q11EdgeS002G034082P05LogH6 q11EdgeS002G034082P05LogH5 q11EdgeS002G034082P05LogH6_exact hBridge32
theorem q11EdgeS002G034082P05LogH4_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 4 2 = q11EdgeS002G034082P05LogH4 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH4 = N3.frac (2314304971496908797704476) (20732758524915954885388977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62198275574747864656166931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31995406185408097983769 : Int) * (1 : Int) * (62198275574747864656166931 : Int) = (31995406185408097983769 : Int) * 5654388688613442241469721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH5) = N3.frac (31995406185408097983769) (62198275574747864656166931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62198275574747864656166931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20732758524915954885388977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62198275574747864656166931 + (31995406185408097983769 : Int) * 9) * (20732758524915954885388977 : Int) = (2314304971496908797704476 : Int) * 9 * 62198275574747864656166931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH5)) = N3.frac (2314304971496908797704476) (20732758524915954885388977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20732758524915954885388977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20732758524915954885388977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2314304971496908797704476 : Int) * 20732758524915954885388977 = (2314304971496908797704476 : Int) * 20732758524915954885388977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH5)) = q11EdgeS002G034082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 4 1 q11EdgeS002G034082P05LogH5 q11EdgeS002G034082P05LogH4 q11EdgeS002G034082P05LogH5_exact hBridge32
theorem q11EdgeS002G034082P05LogH3_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 3 3 = q11EdgeS002G034082P05LogH3 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH3 = N3.frac (117749405180238361669566721964269338794154999215725) (820617527009270839212256744581254948166080768657919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P05LogH4 = N3.frac (2314304971496908797704476) (20732758524915954885388977) := rfl
  have hInt19 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20732758524915954885388977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117231075287038691316036677797322135452297252665417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31995406185408097983769 : Int) * (2314304971496908797704476 : Int) * (117231075287038691316036677797322135452297252665417 : Int) = (74047127599952907647149166706743334551106650044 : Int) * 5654388688613442241469721 * 20732758524915954885388977 := rfl
  have hBridge23 : ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH4) = N3.frac (74047127599952907647149166706743334551106650044) (117231075287038691316036677797322135452297252665417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117231075287038691316036677797322135452297252665417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (820617527009270839212256744581254948166080768657919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117231075287038691316036677797322135452297252665417 + (74047127599952907647149166706743334551106650044 : Int) * 7) * (820617527009270839212256744581254948166080768657919 : Int) = (117749405180238361669566721964269338794154999215725 : Int) * 7 * 117231075287038691316036677797322135452297252665417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH4)) = N3.frac (117749405180238361669566721964269338794154999215725) (820617527009270839212256744581254948166080768657919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (820617527009270839212256744581254948166080768657919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (820617527009270839212256744581254948166080768657919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117749405180238361669566721964269338794154999215725 : Int) * 820617527009270839212256744581254948166080768657919 = (117749405180238361669566721964269338794154999215725 : Int) * 820617527009270839212256744581254948166080768657919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH4)) = q11EdgeS002G034082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 3 2 q11EdgeS002G034082P05LogH4 q11EdgeS002G034082P05LogH3 q11EdgeS002G034082P05LogH4_exact hBridge32
theorem q11EdgeS002G034082P05LogH2_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 2 4 = q11EdgeS002G034082P05LogH2 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH2 = N3.frac (4658927662633316573585861666006822118399732557051356413856113689235143208224) (23200452311995784797639788921492962178416117679552366088201540092456226852995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P05LogH3 = N3.frac (117749405180238361669566721964269338794154999215725) (820617527009270839212256744581254948166080768657919) := rfl
  have hInt19 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (820617527009270839212256744581254948166080768657919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4640090462399156959527957784298592435683223535910473217640308018491245370599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31995406185408097983769 : Int) * (117749405180238361669566721964269338794154999215725 : Int) * (4640090462399156959527957784298592435683223535910473217640308018491245370599 : Int) = (3767440046831922811580776341645936543301804228176639243161134148779567525 : Int) * 5654388688613442241469721 * 820617527009270839212256744581254948166080768657919 := rfl
  have hBridge23 : ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH3) = N3.frac (3767440046831922811580776341645936543301804228176639243161134148779567525) (4640090462399156959527957784298592435683223535910473217640308018491245370599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4640090462399156959527957784298592435683223535910473217640308018491245370599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23200452311995784797639788921492962178416117679552366088201540092456226852995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4640090462399156959527957784298592435683223535910473217640308018491245370599 + (3767440046831922811580776341645936543301804228176639243161134148779567525 : Int) * 5) * (23200452311995784797639788921492962178416117679552366088201540092456226852995 : Int) = (4658927662633316573585861666006822118399732557051356413856113689235143208224 : Int) * 5 * 4640090462399156959527957784298592435683223535910473217640308018491245370599 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH3)) = N3.frac (4658927662633316573585861666006822118399732557051356413856113689235143208224) (23200452311995784797639788921492962178416117679552366088201540092456226852995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23200452311995784797639788921492962178416117679552366088201540092456226852995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23200452311995784797639788921492962178416117679552366088201540092456226852995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4658927662633316573585861666006822118399732557051356413856113689235143208224 : Int) * 23200452311995784797639788921492962178416117679552366088201540092456226852995 = (4658927662633316573585861666006822118399732557051356413856113689235143208224 : Int) * 23200452311995784797639788921492962178416117679552366088201540092456226852995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH3)) = q11EdgeS002G034082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 2 3 q11EdgeS002G034082P05LogH3 q11EdgeS002G034082P05LogH2 q11EdgeS002G034082P05LogH3_exact hBridge32
theorem q11EdgeS002G034082P05LogH1_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 1 5 = q11EdgeS002G034082P05LogH1 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH1 = N3.frac (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721) (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P05LogH2 = N3.frac (4658927662633316573585861666006822118399732557051356413856113689235143208224) (23200452311995784797639788921492962178416117679552366088201540092456226852995) := rfl
  have hInt19 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23200452311995784797639788921492962178416117679552366088201540092456226852995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31995406185408097983769 : Int) * (4658927662633316573585861666006822118399732557051356413856113689235143208224 : Int) * (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) = (149064282954386909471218362311954962327543536750144798619852804948898555254821814648454188539316256 : Int) * 5654388688613442241469721 * 23200452311995784797639788921492962178416117679552366088201540092456226852995 := rfl
  have hBridge23 : ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH2) = N3.frac (149064282954386909471218362311954962327543536750144798619852804948898555254821814648454188539316256) (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 + (149064282954386909471218362311954962327543536750144798619852804948898555254821814648454188539316256 : Int) * 3) * (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) = (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721 : Int) * 3 * 131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH2)) = N3.frac (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721) (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721 : Int) * 131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 = (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721 : Int) * 131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH2)) = q11EdgeS002G034082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 1 4 q11EdgeS002G034082P05LogH2 q11EdgeS002G034082P05LogH1 q11EdgeS002G034082P05LogH2_exact hBridge32
theorem q11EdgeS002G034082P05LogH0_exact : hsum (q11EdgeS002G034082P05LogY ^ 2) 0 6 = q11EdgeS002G034082P05LogH0 := by
  have hBridge1 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt2 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge6 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge8 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P05LogH0 = N3.frac (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244) (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P05LogH1 = N3.frac (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721) (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395) := rfl
  have hInt19 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31995406185408097983769 : Int) * (43877189324175903487084170577531415319310113083612187618631092506788477427928347657793208087009537721 : Int) * (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) = (1403868494701059864955262816852516654084744784973522226356003199507685899536105647970685999167842063152725062249612851250449 : Int) * 5654388688613442241469721 * 131184375123664549732838856645658381070947708640586128460033719105518736618020577529434261695410664395 := rfl
  have hBridge23 : ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH1) = N3.frac (1403868494701059864955262816852516654084744784973522226356003199507685899536105647970685999167842063152725062249612851250449) (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 + (1403868494701059864955262816852516654084744784973522226356003199507685899536105647970685999167842063152725062249612851250449 : Int) * 1) * (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) = (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244 : Int) * 1 * 741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH1)) = N3.frac (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244) (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244 : Int) * 741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 = (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244 : Int) * 741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P05LogY ^ 2) * q11EdgeS002G034082P05LogH1)) = q11EdgeS002G034082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 0 5 q11EdgeS002G034082P05LogH1 q11EdgeS002G034082P05LogH0 q11EdgeS002G034082P05LogH1_exact hBridge32
theorem q11EdgeS002G034082P05LogP0_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P05LogP0 := by
  have hBridge1 : q11EdgeS002G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P05LogP1_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P05LogP1 := by
  have hBridge1 : q11EdgeS002G034082P05LogP1 = N3.frac (31995406185408097983769) (5654388688613442241469721) := rfl
  have hBridge2 : q11EdgeS002G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt4 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge8 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge10 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31995406185408097983769 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 1 * 5654388688613442241469721 := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogP0 * (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31995406185408097983769 : Int) * 5654388688613442241469721 = (31995406185408097983769 : Int) * 5654388688613442241469721 := rfl
  have hBridge19 : (q11EdgeS002G034082P05LogP0 * (q11EdgeS002G034082P05LogY ^ 2)) = q11EdgeS002G034082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 0 q11EdgeS002G034082P05LogP0 q11EdgeS002G034082P05LogP1 q11EdgeS002G034082P05LogP0_exact hBridge19
theorem q11EdgeS002G034082P05LogP2_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P05LogP2 := by
  have hBridge1 : q11EdgeS002G034082P05LogP2 = N3.frac (1023706016969250775733103928386886322987445361) (31972111441919643086191821217451491486990159817841) := rfl
  have hBridge2 : q11EdgeS002G034082P05LogP1 = N3.frac (31995406185408097983769) (5654388688613442241469721) := rfl
  have hBridge3 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt4 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge8 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge10 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge9.trans hBridge8
  have hInt11 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31972111441919643086191821217451491486990159817841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31995406185408097983769 : Int) * (31995406185408097983769 : Int) * (31972111441919643086191821217451491486990159817841 : Int) = (1023706016969250775733103928386886322987445361 : Int) * 5654388688613442241469721 * 5654388688613442241469721 := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogP1 * (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (1023706016969250775733103928386886322987445361) (31972111441919643086191821217451491486990159817841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31972111441919643086191821217451491486990159817841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31972111441919643086191821217451491486990159817841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1023706016969250775733103928386886322987445361 : Int) * 31972111441919643086191821217451491486990159817841 = (1023706016969250775733103928386886322987445361 : Int) * 31972111441919643086191821217451491486990159817841 := rfl
  have hBridge19 : (q11EdgeS002G034082P05LogP1 * (q11EdgeS002G034082P05LogY ^ 2)) = q11EdgeS002G034082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 1 q11EdgeS002G034082P05LogP1 q11EdgeS002G034082P05LogP2 q11EdgeS002G034082P05LogP1_exact hBridge19
theorem q11EdgeS002G034082P05LogP3_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P05LogP3 := by
  have hBridge1 : q11EdgeS002G034082P05LogP3 = N3.frac (32753889827377453586204346281204798637447238653679936353524152345609) (180782745288278842579011342245399705286359358541966488998973039681477092361) := rfl
  have hBridge2 : q11EdgeS002G034082P05LogP2 = N3.frac (1023706016969250775733103928386886322987445361) (31972111441919643086191821217451491486990159817841) := rfl
  have hBridge3 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt4 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge8 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge10 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge9.trans hBridge8
  have hInt11 : (31972111441919643086191821217451491486990159817841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180782745288278842579011342245399705286359358541966488998973039681477092361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1023706016969250775733103928386886322987445361 : Int) * (31995406185408097983769 : Int) * (180782745288278842579011342245399705286359358541966488998973039681477092361 : Int) = (32753889827377453586204346281204798637447238653679936353524152345609 : Int) * 31972111441919643086191821217451491486990159817841 * 5654388688613442241469721 := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogP2 * (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (32753889827377453586204346281204798637447238653679936353524152345609) (180782745288278842579011342245399705286359358541966488998973039681477092361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180782745288278842579011342245399705286359358541966488998973039681477092361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180782745288278842579011342245399705286359358541966488998973039681477092361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32753889827377453586204346281204798637447238653679936353524152345609 : Int) * 180782745288278842579011342245399705286359358541966488998973039681477092361 = (32753889827377453586204346281204798637447238653679936353524152345609 : Int) * 180782745288278842579011342245399705286359358541966488998973039681477092361 := rfl
  have hBridge19 : (q11EdgeS002G034082P05LogP2 * (q11EdgeS002G034082P05LogY ^ 2)) = q11EdgeS002G034082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 2 q11EdgeS002G034082P05LogP2 q11EdgeS002G034082P05LogP3 q11EdgeS002G034082P05LogP2_exact hBridge19
theorem q11EdgeS002G034082P05LogP4_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P05LogP4 := by
  have hBridge1 : q11EdgeS002G034082P05LogP4 = N3.frac (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321) (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281) := rfl
  have hBridge2 : q11EdgeS002G034082P05LogP3 = N3.frac (32753889827377453586204346281204798637447238653679936353524152345609) (180782745288278842579011342245399705286359358541966488998973039681477092361) := rfl
  have hBridge3 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt4 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge8 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge10 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge9.trans hBridge8
  have hInt11 : (180782745288278842579011342245399705286359358541966488998973039681477092361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32753889827377453586204346281204798637447238653679936353524152345609 : Int) * (31995406185408097983769 : Int) * (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 : Int) = (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321 : Int) * 180782745288278842579011342245399705286359358541966488998973039681477092361 * 5654388688613442241469721 := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogP3 * (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321) (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321 : Int) * 1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 = (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321 : Int) * 1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 := rfl
  have hBridge19 : (q11EdgeS002G034082P05LogP3 * (q11EdgeS002G034082P05LogY ^ 2)) = q11EdgeS002G034082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 3 q11EdgeS002G034082P05LogP3 q11EdgeS002G034082P05LogP4 q11EdgeS002G034082P05LogP3_exact hBridge19
theorem q11EdgeS002G034082P05LogP5_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P05LogP5 := by
  have hBridge1 : q11EdgeS002G034082P05LogP5 = N3.frac (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849) (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601) := rfl
  have hBridge2 : q11EdgeS002G034082P05LogP4 = N3.frac (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321) (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281) := rfl
  have hBridge3 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt4 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge8 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge10 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge9.trans hBridge8
  have hInt11 : (1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047974009179047957200737669945001135727243323655231965131636354583701908761552824960420321 : Int) * (31995406185408097983769 : Int) * (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 : Int) = (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849 : Int) * 1022215910054528958957185895940195177176215911485086715272990019004042103517043461268318922301901281 * 5654388688613442241469721 := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogP4 * (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849) (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849 : Int) * 5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 = (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849 : Int) * 5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 := rfl
  have hBridge19 : (q11EdgeS002G034082P05LogP4 * (q11EdgeS002G034082P05LogY ^ 2)) = q11EdgeS002G034082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 4 q11EdgeS002G034082P05LogP4 q11EdgeS002G034082P05LogP5 q11EdgeS002G034082P05LogP4_exact hBridge19
theorem q11EdgeS002G034082P05LogP6_exact : (q11EdgeS002G034082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P05LogP6 := by
  have hBridge1 : q11EdgeS002G034082P05LogP6 = N3.frac (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881) (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321) := rfl
  have hBridge2 : q11EdgeS002G034082P05LogP5 = N3.frac (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849) (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601) := rfl
  have hBridge3 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hInt4 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge8 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge10 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge9.trans hBridge8
  have hInt11 : (5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33530354095434233862420382301773357196183507463289268736690628626876449658767002856256561222375019095226875769849 : Int) * (31995406185408097983769 : Int) * (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 : Int) = (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881 : Int) * 5780006079133024427825789162586201270526825480238177962998330142248439037415711883356395430521184957849108560879982092612601 * 5654388688613442241469721 := rfl
  have hBridge15 : (q11EdgeS002G034082P05LogP5 * (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881) (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881 : Int) * 32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 = (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881 : Int) * 32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 := rfl
  have hBridge19 : (q11EdgeS002G034082P05LogP5 * (q11EdgeS002G034082P05LogY ^ 2)) = q11EdgeS002G034082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05LogY ^ 2) 5 q11EdgeS002G034082P05LogP5 q11EdgeS002G034082P05LogP6 q11EdgeS002G034082P05LogP5_exact hBridge19
def q11EdgeS002G034082P05LogPositive : QI := ⟨((927853707205 : Rat) / 1099511627776), ((927853707207 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P05LogPositive_exact : logPos q11EdgeS002G034082P05LogArgument q11EdgeS002G034082P05LogK = q11EdgeS002G034082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P05LogArgument q11EdgeS002G034082P05LogK q11EdgeS002G034082P05LogDown q11EdgeS002G034082P05LogUp q11EdgeS002G034082P05LogY q11EdgeS002G034082P05LogH0 q11EdgeS002G034082P05LogP6 q11EdgeS002G034082P05LogPositive
    q11EdgeS002G034082P05LogDown_exact q11EdgeS002G034082P05LogUp_exact q11EdgeS002G034082P05LogY_exact q11EdgeS002G034082P05LogH0_exact q11EdgeS002G034082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P05LogDown = N3.frac (1278384225413) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P05LogUp = N3.frac (639192112707) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082P05LogY = N3.frac (178872597637) (2377895853189) := rfl
  have hBridge7 : q11EdgeS002G034082P05LogH0 = N3.frac (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244) (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795) := rfl
  have hBridge8 : q11EdgeS002G034082P05LogP6 = N3.frac (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881) (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278384225413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278384225412 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377895853189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377895853188 rfl
  have hInt15 : (0 : Int) * 2377895853189 ≤ (178872597637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178872597637 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G034082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178872597637 : Int) * (743171315316772528102598205348748346371694014748873027477808371454724029034552464012041432916053244987121657041847314736534244 : Int) * (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) = (132932983660017107616751323839624964222113132346256308643240061773811087608373008465592809952966119688649599406815062400056990490883981428 : Int) * 2377895853189 * 741767446822071468237642942531895829717609269963899505251452368255216343135016358364070746916885402923968931979597701885283795 := rfl
  have hBridge21 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0) = N3.frac (132932983660017107616751323839624964222113132346256308643240061773811087608373008465592809952966119688649599406815062400056990490883981428) (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (132932983660017107616751323839624964222113132346256308643240061773811087608373008465592809952966119688649599406815062400056990490883981428 : Int) * (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) = (265865967320034215233502647679249928444226264692512617286480123547622175216746016931185619905932239377299198813630124800113980981767962856 : Int) * 1 * 1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) = N3.frac (265865967320034215233502647679249928444226264692512617286480123547622175216746016931185619905932239377299198813630124800113980981767962856) (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77715345795813482140436714453418480882655248115669356518391924534051048613618048891485152334204625254681674534412253364827693541114509240149453578873531871579669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178872597637 : Int) * (1072817298823980236283828881616016792658627931470883865759537389956158665939100334770995686801394213110743640327208293729361416581580881 : Int) * (77715345795813482140436714453418480882655248115669356518391924534051048613618048891485152334204625254681674534412253364827693541114509240149453578873531871579669 : Int) = (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * 2377895853189 * 32682400993966706056817790753210047517711259970317097139914980614000472491497279881328833974224301586160881174062019285135601729914737570802924554321 := rfl
  have hBridge31 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) = N3.frac (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197) (77715345795813482140436714453418480882655248115669356518391924534051048613618048891485152334204625254681674534412253364827693541114509240149453578873531871579669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377895853189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178872597637 : Int) * (178872597637 : Int) * (5654388688613442241469721 : Int) = (31995406185408097983769 : Int) * 2377895853189 * 2377895853189 := rfl
  have hBridge36 : (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) = N3.frac (31995406185408097983769) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G034082P05LogY ^ 2) = (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogY) := pow_two q11EdgeS002G034082P05LogY
  have hBridge38 : (q11EdgeS002G034082P05LogY ^ 2) = N3.frac (31995406185408097983769) (5654388688613442241469721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5654388688613442241469721 - (31995406185408097983769 : Int) * 1) * (5654388688613442241469721 : Int) = (5622393282428034143485952 : Int) * 1 * 5654388688613442241469721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2)) = N3.frac (5622393282428034143485952) (5654388688613442241469721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77715345795813482140436714453418480882655248115669356518391924534051048613618048891485152334204625254681674534412253364827693541114509240149453578873531871579669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5654388688613442241469721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77275592854777827451169289274185010549150364038005533735285950514239885359327400659280255380466371264790052544765261082695003153500650676212490738301115960393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5622393282428034143485952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * 5654388688613442241469721 * (77275592854777827451169289274185010549150364038005533735285950514239885359327400659280255380466371264790052544765261082695003153500650676212490738301115960393728 : Int) = (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * 77715345795813482140436714453418480882655248115669356518391924534051048613618048891485152334204625254681674534412253364827693541114509240149453578873531871579669 * (5622393282428034143485952 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))) = N3.frac (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197) (77275592854777827451169289274185010549150364038005533735285950514239885359327400659280255380466371264790052544765261082695003153500650676212490738301115960393728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77275592854777827451169289274185010549150364038005533735285950514239885359327400659280255380466371264790052544765261082695003153500650676212490738301115960393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * (38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 : Int) = (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * 1 * 77275592854777827451169289274185010549150364038005533735285950514239885359327400659280255380466371264790052544765261082695003153500650676212490738301115960393728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2)))) = N3.frac (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197) (38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G034082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G034082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G034082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639192112707 : Int) * 1099511627776 - (1278384225413 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G034082P05LogUp - q11EdgeS002G034082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278384225413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278384225413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278384225413 : Int) = (1 : Int) * 1099511627776 * (1278384225413 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G034082P05LogUp - q11EdgeS002G034082P05LogDown) / q11EdgeS002G034082P05LogDown) = N3.frac (1) (1278384225413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((265865967320034215233502647679249928444226264692512617286480123547622175216746016931185619905932239377299198813630124800113980981767962856 : Int) * 38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 - (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * 1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255) * (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) = (2242204543029513560431766683681538928756858975747835136423582776553732689438164478146961924000768875988239870684729859639698019863956588675357564385052539524092523 : Int) * 1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 * 38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) = N3.frac (2242204543029513560431766683681538928756858975747835136423582776553732689438164478146961924000768875988239870684729859639698019863956588675357564385052539524092523) (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G034082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2242204543029513560431766683681538928756858975747835136423582776553732689438164478146961924000768875988239870684729859639698019863956588675357564385052539524092523 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640) * (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 : Int) = (1197161789975796560074296502380876450209113145178363236616957722935947776699076115158914472140842584067375534060764409750675171346143977378510721904682660145949376385915265546363 : Int) * 14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogK : Rat) * L2.lo)) = N3.frac (1197161789975796560074296502380876450209113145178363236616957722935947776699076115158914472140842584067375534060764409750675171346143977378510721904682660145949376385915265546363) (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((265865967320034215233502647679249928444226264692512617286480123547622175216746016931185619905932239377299198813630124800113980981767962856 : Int) * 38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 + (191897617030555010091637511671061478087862009482481019300760852948885134122655390927264312023088258612378277298105376147741374841149456912484978197 : Int) * 1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255) * (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) = (2242204543029661321596880211039309489640845693085962790170884286938594275294935119700236368651782869508497648643861390913217561003590349533985249466875152957304213 : Int) * 1763845735828795820641283879038226929852025555938142245269357315193632285558816306493603785023083706456431138807754584065490583514920772255 * 38637796427388913725584644637092505274575182019002766867642975257119942679663700329640127690233185632395026272382630541347501576750325338106245369150557980196864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) = N3.frac (2242204543029661321596880211039309489640845693085962790170884286938594275294935119700236368651782869508497648643861390913217561003590349533985249466875152957304213) (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278384225413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2242204543029661321596880211039309489640845693085962790170884286938594275294935119700236368651782869508497648643861390913217561003590349533985249466875152957304213 : Int) * 1278384225413 + (1 : Int) * 14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640) * (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) = (2242204543041297534973761465702552952309012663347785667685806075675763530278146662085784936901426196008116401858787474686742566883534589833596193126189773126233493 : Int) * 14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 * 1278384225413 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogUp - q11EdgeS002G034082P05LogDown) / q11EdgeS002G034082P05LogDown)) = N3.frac (2242204543041297534973761465702552952309012663347785667685806075675763530278146662085784936901426196008116401858787474686742566883534589833596193126189773126233493) (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G034082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2242204543041297534973761465702552952309012663347785667685806075675763530278146662085784936901426196008116401858787474686742566883534589833596193126189773126233493 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640) * (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 : Int) = (1197161789976920367462303698201261310756799128434248470094830070214480463512814435453563042280949533363066831623821106786990768130205916037859917084448944025926781406354696243077 : Int) * 14875551624544731784350088185280614530711445077316065244042545473991177931670524626911449160739776468472085114867312758418788107048875255170904467122964822375792640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogUp - q11EdgeS002G034082P05LogDown) / q11EdgeS002G034082P05LogDown)) + ((q11EdgeS002G034082P05LogK : Rat) * L2.hi)) = N3.frac (1197161789976920367462303698201261310756799128434248470094830070214480463512814435453563042280949533363066831623821106786990768130205916037859917084448944025926781406354696243077) (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (927853707205 : Int) * 1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 ≤ (1197161789975796560074296502380876450209113145178363236616957722935947776699076115158914472140842584067375534060764409750675171346143977378510721904682660145949376385915265546363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1337566396981371413288035446513129971673843377319903110075603222229666435763085747597298673655422884806550334047178234681921888229823249759980245975583469849789580488872126578688 rfl
  have hInt114 : (1197161789975796560074296502380876450209113145178363236616957722935947776699076115158914472140842584067375534060764409750675171346143977378510721904682660145949376385915265546363 : Int) * 1099511627776 < ((927853707205 : Int)+1) * 1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81076755688986461043447267689809493916771425738345909932726691290305214519824086969909536406582775104804218685986815673873791534817105843324089344218320614210419511127873421311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogK : Rat) * L2.lo))) = N3.frac (927853707205) 1099511627776 := root129_rdn_cert (927853707205 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((927853707207 : Int)-1) * 1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 < (1197161789976920367462303698201261310756799128434248470094830070214480463512814435453563042280949533363066831623821106786990768130205916037859917084448944025926781406354696243077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154562534805500236229094475883168825860681967358888323424711448105926252357281209649990666428452551649246741891449990026939157012479647057035638772247287509582576647624040906751 rfl
  have hInt118 : (1197161789976920367462303698201261310756799128434248470094830070214480463512814435453563042280949533363066831623821106786990768130205916037859917084448944025926781406354696243077 : Int) * 1099511627776 ≤ (927853707207 : Int) * 1418643152670357874331482714202939465590614803058249020008329913519971650282909834567208210062005659911354552733165050355795679764640355603304335319801790464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264080617864857638102388238319770639729932835699360696583618465414045397925628624917217543633553108262107810841715060328856522752160708546268696547554502954417423352375959093248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogUp - q11EdgeS002G034082P05LogDown) / q11EdgeS002G034082P05LogDown)) + ((q11EdgeS002G034082P05LogK : Rat) * L2.hi))) = N3.frac (927853707207) 1099511627776 := root129_rup_cert (927853707207 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G034082P05LogPositive.lo = N3.frac (927853707205) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G034082P05LogPositive.hi = N3.frac (927853707207) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (927853707205 : Int) * 1099511627776 = (927853707205 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogK : Rat) * L2.lo))) = q11EdgeS002G034082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (927853707207 : Int) * 1099511627776 = (927853707207 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G034082P05LogY * q11EdgeS002G034082P05LogP6) / ((1 : Rat) - (q11EdgeS002G034082P05LogY ^ 2))))) + ((q11EdgeS002G034082P05LogUp - q11EdgeS002G034082P05LogDown) / q11EdgeS002G034082P05LogDown)) + ((q11EdgeS002G034082P05LogK : Rat) * L2.hi))) = q11EdgeS002G034082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G034082P05LogValue : QI := ⟨((927853707205 : Rat) / 1099511627776), ((927853707207 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G034082P05LogValue_exact : logI q11EdgeS002G034082P05LogArgument = q11EdgeS002G034082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P05LogArgument q11EdgeS002G034082P05LogK q11EdgeS002G034082P05LogPositive q11EdgeS002G034082P05LogValue q11EdgeS002G034082P05LogK_exact q11EdgeS002G034082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P05LogArgument = N3.frac (57655292258834679045103157417628565619449) (24794057600689383196896468282949506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24794057600689383196896468282949506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24794057600689383196896468282949506249999 rfl
  have hInt7 : (0 : Int) * 24794057600689383196896468282949506250000 < (57655292258834679045103157417628565619449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57655292258834679045103157417628565619448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P05LogPositive.lo = N3.frac (927853707205) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G034082P05LogPositive.hi = N3.frac (927853707207) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G034082P05LogValue.lo = N3.frac (927853707205) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G034082P05LogValue.hi = N3.frac (927853707207) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (927853707205 : Int) * 1099511627776 = (927853707205 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G034082P05LogPositive.lo = q11EdgeS002G034082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (927853707207 : Int) * 1099511627776 = (927853707207 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G034082P05LogPositive.hi = q11EdgeS002G034082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P05AtanMagnitude : Rat := ((18310725869123586761 : Rat) / 2423405381250000000)
def q11EdgeS002G034082P05AtanReduced : Rat := ((2423405381250000000 : Rat) / 18310725869123586761)
def q11EdgeS002G034082P05AtanRatio : Rat := ((-8617104344123586761 : Rat) / 75666308857744347044)
def q11EdgeS002G034082P05AtanDown : Rat := ((-31303913747 : Rat) / 274877906944)
def q11EdgeS002G034082P05AtanUp : Rat := ((-125215654987 : Rat) / 1099511627776)
def q11EdgeS002G034082P05AtanIndex : Nat := 1
theorem q11EdgeS002G034082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P05AtanArgument = q11EdgeS002G034082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P05AtanArgument = N3.frac (18310725869123586761) (2423405381250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2423405381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2423405381249999999 rfl
  have hInt5 : (0 : Int) * 2423405381250000000 ≤ (18310725869123586761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18310725869123586761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P05AtanMagnitude = N3.frac (18310725869123586761) (2423405381250000000) := rfl
  have hInt8 : (2423405381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2423405381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18310725869123586761 : Int) * 2423405381250000000 = (18310725869123586761 : Int) * 2423405381250000000 := rfl
  have hBridge11 : q11EdgeS002G034082P05AtanArgument = q11EdgeS002G034082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P05AtanMagnitude = q11EdgeS002G034082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P05AtanMagnitude = N3.frac (18310725869123586761) (2423405381250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2423405381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2423405381249999999 rfl
  have hInt5 : (1 : Int) * 2423405381250000000 < (18310725869123586761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15887320487873586760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2423405381250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2423405381250000000 * (18310725869123586761 : Int) = (2423405381250000000 : Int) * 1 * (18310725869123586761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P05AtanMagnitude) = N3.frac (2423405381250000000) (18310725869123586761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P05AtanReduced = N3.frac (2423405381250000000) (18310725869123586761) := rfl
  have hInt14 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2423405381250000000 : Int) * 18310725869123586761 = (2423405381250000000 : Int) * 18310725869123586761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P05AtanMagnitude) = q11EdgeS002G034082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P05AtanIndex_exact : atIdx q11EdgeS002G034082P05AtanReduced = q11EdgeS002G034082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P05AtanReduced = N3.frac (2423405381250000000) (18310725869123586761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (18310725869123586761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18310725869123586760 rfl
  have hInt12 : (1 : Int) * 18310725869123586761 ≤ (2423405381250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1076517180876413239 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G034082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (18310725869123586761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18310725869123586760 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2423405381250000000 : Int) * 8 < (3 : Int) * 18310725869123586761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35544934557370760282 rfl
  have hBridge25 : q11EdgeS002G034082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G034082P05AtanIndex]
theorem q11EdgeS002G034082P05AtanRatio_exact : (q11EdgeS002G034082P05AtanReduced - (q11EdgeS002G034082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P05AtanReduced * ((q11EdgeS002G034082P05AtanIndex : Rat) / 4)) = q11EdgeS002G034082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P05AtanReduced = N3.frac (2423405381250000000) (18310725869123586761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G034082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G034082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73242903476494347044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2423405381250000000 : Int) * 4 - (1 : Int) * 18310725869123586761) * (73242903476494347044 : Int) = (-8617104344123586761 : Int) * 18310725869123586761 * 4 := rfl
  have hBridge16 : (q11EdgeS002G034082P05AtanReduced - ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8617104344123586761) (73242903476494347044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2423405381250000000 : Int) * (1 : Int) * (18310725869123586761 : Int) = (605851345312500000 : Int) * 18310725869123586761 * 4 := rfl
  have hBridge22 : (q11EdgeS002G034082P05AtanReduced * ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (605851345312500000) (18310725869123586761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 18310725869123586761 + (605851345312500000 : Int) * 1) * (18310725869123586761 : Int) = (18916577214436086761 : Int) * 1 * 18310725869123586761 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P05AtanReduced * ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18916577214436086761) (18310725869123586761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (73242903476494347044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18310725869123586761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75666308857744347044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18916577214436086761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8617104344123586761 : Int) * 18310725869123586761 * (75666308857744347044 : Int) = (-8617104344123586761 : Int) * 73242903476494347044 * (18916577214436086761 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P05AtanReduced - ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P05AtanReduced * ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8617104344123586761) (75666308857744347044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P05AtanRatio = N3.frac (-8617104344123586761) (75666308857744347044) := rfl
  have hInt35 : (75666308857744347044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75666308857744347044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8617104344123586761 : Int) * 75666308857744347044 = (-8617104344123586761 : Int) * 75666308857744347044 := rfl
  have hBridge38 : ((q11EdgeS002G034082P05AtanReduced - ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P05AtanReduced * ((q11EdgeS002G034082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P05AtanDown_exact : rdn q11EdgeS002G034082P05AtanRatio = q11EdgeS002G034082P05AtanDown := by
  have hBridge1 : q11EdgeS002G034082P05AtanRatio = N3.frac (-8617104344123586761) (75666308857744347044) := rfl
  have hInt2 : 0 < (75666308857744347044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125215654988 : Int) * 75666308857744347044 ≤ (-8617104344123586761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23798791666168181936 rfl
  have hInt4 : (-8617104344123586761 : Int) * 1099511627776 < ((-125215654988 : Int)+1) * 75666308857744347044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51867517191576165107 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P05AtanRatio) = N3.frac (-125215654988) 1099511627776 := root129_rdn_cert (-125215654988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125215654988 : Int) * 274877906944 = (-31303913747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P05AtanRatio) = q11EdgeS002G034082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P05AtanUp_exact : rup q11EdgeS002G034082P05AtanRatio = q11EdgeS002G034082P05AtanUp := by
  have hBridge1 : q11EdgeS002G034082P05AtanRatio = N3.frac (-8617104344123586761) (75666308857744347044) := rfl
  have hInt2 : 0 < (75666308857744347044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125215654987 : Int)-1) * 75666308857744347044 < (-8617104344123586761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23798791666168181935 rfl
  have hInt4 : (-8617104344123586761 : Int) * 1099511627776 ≤ (-125215654987 : Int) * 75666308857744347044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51867517191576165108 rfl
  have hBridge5 : (rup q11EdgeS002G034082P05AtanRatio) = N3.frac (-125215654987) 1099511627776 := root129_rup_cert (-125215654987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P05AtanUp = N3.frac (-125215654987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125215654987 : Int) * 1099511627776 = (-125215654987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P05AtanRatio) = q11EdgeS002G034082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P05AtanH0 : Rat := ((8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G034082P05AtanH1 : Rat := ((37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G034082P05AtanH2 : Rat := ((296190278565171631169590417120679738330481144356365203818505435789693853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G034082P05AtanH3 : Rat := ((559549365165550529237620684222247824286812166959 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G034082P05AtanH4 : Rat := ((822317085842141017390415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G034082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P05AtanP1 : Rat := ((979935015879615580009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G034082P05AtanP2 : Rat := ((960272635346982438954429798864569480440081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G034082P05AtanP3 : Rat := ((941004780167505537629052662275637079831724474513596629385940729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G034082P05AtanP4 : Rat := ((922123534196238707027390708699164888176247224214517790489219306375707602849431286561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G034082P05AtanP5 : Rat := ((903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G034082P05AtanP6 : Rat := ((885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G034082P05AtanH6_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 6 0 = q11EdgeS002G034082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P05AtanH5_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 5 1 = q11EdgeS002G034082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-979935015879615580009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH6)) = q11EdgeS002G034082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P05AtanDown ^ 2) 5 0 q11EdgeS002G034082P05AtanH6 q11EdgeS002G034082P05AtanH5 q11EdgeS002G034082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c31161b988249981 : q11EdgeS002G034082P05AtanH4 = N3.frac (822317085842141017390415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanH4_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 4 2 = q11EdgeS002G034082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH4 = N3.frac (822317085842141017390415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c31161b988249981
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-979935015879615580009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-979935015879615580009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH5) = N3.frac (-979935015879615580009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-979935015879615580009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822317085842141017390415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH5)) = N3.frac (822317085842141017390415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822317085842141017390415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822317085842141017390415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH5)) = q11EdgeS002G034082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P05AtanDown ^ 2) 4 1 q11EdgeS002G034082P05AtanH5 q11EdgeS002G034082P05AtanH4 q11EdgeS002G034082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fd2a35b95c11b58e : q11EdgeS002G034082P05AtanH3 = N3.frac (559549365165550529237620684222247824286812166959) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanH3_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 3 3 = q11EdgeS002G034082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH3 = N3.frac (559549365165550529237620684222247824286812166959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fd2a35b95c11b58e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P05AtanH4 = N3.frac (822317085842141017390415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c31161b988249981
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-979935015879615580009 : Int) * (822317085842141017390415 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-805817306572797665922937097107464245822213735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH4) = N3.frac (-805817306572797665922937097107464245822213735) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-805817306572797665922937097107464245822213735 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559549365165550529237620684222247824286812166959 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH4)) = N3.frac (559549365165550529237620684222247824286812166959) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559549365165550529237620684222247824286812166959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559549365165550529237620684222247824286812166959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH4)) = q11EdgeS002G034082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P05AtanDown ^ 2) 3 2 q11EdgeS002G034082P05AtanH4 q11EdgeS002G034082P05AtanH3 q11EdgeS002G034082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8571012d751c34f6 : q11EdgeS002G034082P05AtanH2 = N3.frac (296190278565171631169590417120679738330481144356365203818505435789693853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanH2_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 2 4 = q11EdgeS002G034082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH2 = N3.frac (296190278565171631169590417120679738330481144356365203818505435789693853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8571012d751c34f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P05AtanH3 = N3.frac (559549365165550529237620684222247824286812166959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fd2a35b95c11b58e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-979935015879615580009 : Int) * (559549365165550529237620684222247824286812166959 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-548322016038932574735489232838785315761502600152932770394278930722631 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH3) = N3.frac (-548322016038932574735489232838785315761502600152932770394278930722631) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-548322016038932574735489232838785315761502600152932770394278930722631 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296190278565171631169590417120679738330481144356365203818505435789693853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH3)) = N3.frac (296190278565171631169590417120679738330481144356365203818505435789693853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296190278565171631169590417120679738330481144356365203818505435789693853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296190278565171631169590417120679738330481144356365203818505435789693853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH3)) = q11EdgeS002G034082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P05AtanDown ^ 2) 2 3 q11EdgeS002G034082P05AtanH3 q11EdgeS002G034082P05AtanH2 q11EdgeS002G034082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_604b4108c6708114 : q11EdgeS002G034082P05AtanH1 = N3.frac (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanH1_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 1 5 = q11EdgeS002G034082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH1 = N3.frac (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_604b4108c6708114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P05AtanH2 = N3.frac (296190278565171631169590417120679738330481144356365203818505435789693853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8571012d751c34f6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-979935015879615580009 : Int) * (296190278565171631169590417120679738330481144356365203818505435789693853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-290247225329149224540877777602881453989651066931972422466427417245995343154633660451136984677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH2) = N3.frac (-290247225329149224540877777602881453989651066931972422466427417245995343154633660451136984677) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-290247225329149224540877777602881453989651066931972422466427417245995343154633660451136984677 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH2)) = N3.frac (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH2)) = q11EdgeS002G034082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P05AtanDown ^ 2) 1 4 q11EdgeS002G034082P05AtanH2 q11EdgeS002G034082P05AtanH1 q11EdgeS002G034082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10367c111964e124 : q11EdgeS002G034082P05AtanH0 = N3.frac (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanH0_exact : hsum (-q11EdgeS002G034082P05AtanDown ^ 2) 0 6 = q11EdgeS002G034082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge8 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (-979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P05AtanH0 = N3.frac (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_10367c111964e124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P05AtanH1 = N3.frac (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_604b4108c6708114
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-979935015879615580009 : Int) * (37354177617332153649699998544202426962241484848014529489289448086822971076471828669818046523803 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-36604666636610364857329900802698953856585587304858894312612483219083161896341270668170976136324466607575322069454227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH1) = N3.frac (-36604666636610364857329900802698953856585587304858894312612483219083161896341270668170976136324466607575322069454227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-36604666636610364857329900802698953856585587304858894312612483219083161896341270668170976136324466607575322069454227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH1)) = N3.frac (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P05AtanDown ^ 2)) * q11EdgeS002G034082P05AtanH1)) = q11EdgeS002G034082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P05AtanDown ^ 2) 0 5 q11EdgeS002G034082P05AtanH1 q11EdgeS002G034082P05AtanH0 q11EdgeS002G034082P05AtanH1_exact hBridge33
theorem q11EdgeS002G034082P05AtanP0_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8eabe9428d9a9c1 : q11EdgeS002G034082P05AtanP1 = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanP1_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP1 = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8eabe9428d9a9c1
  have hBridge2 : q11EdgeS002G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge10 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (979935015879615580009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05AtanP0 * (q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979935015879615580009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (979935015879615580009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P05AtanP0 * (q11EdgeS002G034082P05AtanDown ^ 2)) = q11EdgeS002G034082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05AtanDown ^ 2) 0 q11EdgeS002G034082P05AtanP0 q11EdgeS002G034082P05AtanP1 q11EdgeS002G034082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bf29feea7d1832b : q11EdgeS002G034082P05AtanP2 = N3.frac (960272635346982438954429798864569480440081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanP2_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP2 = N3.frac (960272635346982438954429798864569480440081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4bf29feea7d1832b
  have hBridge2 : q11EdgeS002G034082P05AtanP1 = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8eabe9428d9a9c1
  have hBridge3 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge10 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979935015879615580009 : Int) * (979935015879615580009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (960272635346982438954429798864569480440081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05AtanP1 * (q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (960272635346982438954429798864569480440081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (960272635346982438954429798864569480440081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (960272635346982438954429798864569480440081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P05AtanP1 * (q11EdgeS002G034082P05AtanDown ^ 2)) = q11EdgeS002G034082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05AtanDown ^ 2) 1 q11EdgeS002G034082P05AtanP1 q11EdgeS002G034082P05AtanP2 q11EdgeS002G034082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b666f7e7ac9f41ac : q11EdgeS002G034082P05AtanP3 = N3.frac (941004780167505537629052662275637079831724474513596629385940729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanP3_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP3 = N3.frac (941004780167505537629052662275637079831724474513596629385940729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b666f7e7ac9f41ac
  have hBridge2 : q11EdgeS002G034082P05AtanP2 = N3.frac (960272635346982438954429798864569480440081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4bf29feea7d1832b
  have hBridge3 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge10 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (960272635346982438954429798864569480440081 : Int) * (979935015879615580009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (941004780167505537629052662275637079831724474513596629385940729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05AtanP2 * (q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (941004780167505537629052662275637079831724474513596629385940729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (941004780167505537629052662275637079831724474513596629385940729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (941004780167505537629052662275637079831724474513596629385940729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P05AtanP2 * (q11EdgeS002G034082P05AtanDown ^ 2)) = q11EdgeS002G034082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05AtanDown ^ 2) 2 q11EdgeS002G034082P05AtanP2 q11EdgeS002G034082P05AtanP3 q11EdgeS002G034082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dfcd394a5db88ccb : q11EdgeS002G034082P05AtanP4 = N3.frac (922123534196238707027390708699164888176247224214517790489219306375707602849431286561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanP4_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP4 = N3.frac (922123534196238707027390708699164888176247224214517790489219306375707602849431286561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfcd394a5db88ccb
  have hBridge2 : q11EdgeS002G034082P05AtanP3 = N3.frac (941004780167505537629052662275637079831724474513596629385940729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b666f7e7ac9f41ac
  have hBridge3 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge10 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (941004780167505537629052662275637079831724474513596629385940729 : Int) * (979935015879615580009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (922123534196238707027390708699164888176247224214517790489219306375707602849431286561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05AtanP3 * (q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (922123534196238707027390708699164888176247224214517790489219306375707602849431286561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (922123534196238707027390708699164888176247224214517790489219306375707602849431286561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (922123534196238707027390708699164888176247224214517790489219306375707602849431286561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P05AtanP3 * (q11EdgeS002G034082P05AtanDown ^ 2)) = q11EdgeS002G034082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05AtanDown ^ 2) 3 q11EdgeS002G034082P05AtanP3 q11EdgeS002G034082P05AtanP4 q11EdgeS002G034082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ea2553b23e7dec1 : q11EdgeS002G034082P05AtanP5 = N3.frac (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanP5_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP5 = N3.frac (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ea2553b23e7dec1
  have hBridge2 : q11EdgeS002G034082P05AtanP4 = N3.frac (922123534196238707027390708699164888176247224214517790489219306375707602849431286561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfcd394a5db88ccb
  have hBridge3 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge10 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (922123534196238707027390708699164888176247224214517790489219306375707602849431286561 : Int) * (979935015879615580009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05AtanP4 * (q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P05AtanP4 * (q11EdgeS002G034082P05AtanDown ^ 2)) = q11EdgeS002G034082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05AtanDown ^ 2) 4 q11EdgeS002G034082P05AtanP4 q11EdgeS002G034082P05AtanP5 q11EdgeS002G034082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d9c3d49170477ef0 : q11EdgeS002G034082P05AtanP6 = N3.frac (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanP6_exact : (q11EdgeS002G034082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P05AtanP6 = N3.frac (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d9c3d49170477ef0
  have hBridge2 : q11EdgeS002G034082P05AtanP5 = N3.frac (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7ea2553b23e7dec1
  have hBridge3 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31303913747 : Int) * (-31303913747 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979935015879615580009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P05AtanDown ^ 2) = (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanDown) := pow_two q11EdgeS002G034082P05AtanDown
  have hBridge10 : (q11EdgeS002G034082P05AtanDown ^ 2) = N3.frac (979935015879615580009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (903621140125558417686440175448091277664737631311439182585249314050992409473140205285816355639145101959049 : Int) * (979935015879615580009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P05AtanP5 * (q11EdgeS002G034082P05AtanDown ^ 2)) = N3.frac (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P05AtanP5 * (q11EdgeS002G034082P05AtanDown ^ 2)) = q11EdgeS002G034082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P05AtanDown ^ 2) 5 q11EdgeS002G034082P05AtanP5 q11EdgeS002G034082P05AtanP6 q11EdgeS002G034082P05AtanP5_exact hBridge19
def q11EdgeS002G034082P05AtanSeries : QI := ⟨((-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203 : Rat) / (45045 * 2 ^ 494)), ((-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G034082P05AtanShifted : QI := ⟨((28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G034082P05AtanPositive : QI := ⟨((316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G034082P05AtanValue : QI := ⟨((197803805635 : Rat) / 137438953472), ((791215222541 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2bd7615d8602e840 : q11EdgeS002G034082P05AtanSeries.lo = N3.frac (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b2775c303c019a7 : q11EdgeS002G034082P05AtanSeries.hi = N3.frac (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanSeries_exact : atser q11EdgeS002G034082P05AtanRatio = q11EdgeS002G034082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P05AtanRatio q11EdgeS002G034082P05AtanDown q11EdgeS002G034082P05AtanUp q11EdgeS002G034082P05AtanH0 q11EdgeS002G034082P05AtanP6 q11EdgeS002G034082P05AtanSeries
    q11EdgeS002G034082P05AtanDown_exact q11EdgeS002G034082P05AtanUp_exact q11EdgeS002G034082P05AtanH0_exact q11EdgeS002G034082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P05AtanDown = N3.frac (-31303913747) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G034082P05AtanUp = N3.frac (-125215654987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P05AtanH0 = N3.frac (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_10367c111964e124
  have hBridge7 : q11EdgeS002G034082P05AtanP6 = N3.frac (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d9c3d49170477ef0
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31303913747 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31303913746 rfl
  have hBridge11 : q11EdgeS002G034082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-31303913747 : Int) * (8496392300270069039551849720884652410805995448455314399714939807137880959243523402366231059687190076854610052081365613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-265970331728329166019866235196879183603946492268919746352443557109941040484512878956048472797920206966651014129674246975323781911 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanH0) = N3.frac (-265970331728329166019866235196879183603946492268919746352443557109941040484512878956048472797920206966651014129674246975323781911) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G034082P05AtanDown) = N3.frac (31303913747) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31303913747) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31303913747 : Int) * (885489996298095423198874949282598316721016366385281683671084401249551885008780870824632177529551671362002447965355328301051441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) = N3.frac (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) / (13 : Rat)) = N3.frac (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-265970331728329166019866235196879183603946492268919746352443557109941040484512878956048472797920206966651014129674246975323781911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanH0) - (((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) / (13 : Rat))) = N3.frac (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-265970331728329166019866235196879183603946492268919746352443557109941040484512878956048472797920206966651014129674246975323781911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (27719302467946928428193044239781457234682084195500207995938564414673111230716138717917834448385877063895814644310338841342982358474059427 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-261249951038153135382113528111066879102845738682793322480204703601879389359966874597061668393470307546879002620437182603865298305933935490770646188721093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanH0) + (((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) / (13 : Rat))) = N3.frac (-261249951038153135382113528111066879102845738682793322480204703601879389359966874597061668393470307546879002620437182603865298305933935490770646188721093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-125215654987 : Int) * 274877906944 - (-31303913747 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G034082P05AtanUp - q11EdgeS002G034082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-261249951038153135382113528111066879102845738682793322480204703601879389359966874597061668393470307546879002620437182603865298305933935490770646188721093 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanH0) + (((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P05AtanUp - q11EdgeS002G034082P05AtanDown)) = N3.frac (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G034082P05AtanSeries.lo = N3.frac (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bd7615d8602e840
  have hBridge53 : q11EdgeS002G034082P05AtanSeries.hi = N3.frac (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b2775c303c019a7
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanH0) - (((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) / (13 : Rat))) = q11EdgeS002G034082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G034082P05AtanDown * q11EdgeS002G034082P05AtanH0) + (((-q11EdgeS002G034082P05AtanDown) * q11EdgeS002G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P05AtanUp - q11EdgeS002G034082P05AtanDown)) = q11EdgeS002G034082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_88885d477cab5d1e : q11EdgeS002G034082P05AtanShifted.lo = N3.frac (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1eaef8c9b74b833d : q11EdgeS002G034082P05AtanShifted.hi = N3.frac (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanShifted_exact : atanS q11EdgeS002G034082P05AtanReduced = q11EdgeS002G034082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P05AtanReduced q11EdgeS002G034082P05AtanRatio q11EdgeS002G034082P05AtanIndex q11EdgeS002G034082P05AtanSeries q11EdgeS002G034082P05AtanShifted
    q11EdgeS002G034082P05AtanIndex_exact q11EdgeS002G034082P05AtanRatio_exact q11EdgeS002G034082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G034082P05AtanSeries.lo = N3.frac (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bd7615d8602e840
  have hBridge9 : q11EdgeS002G034082P05AtanSeries.hi = N3.frac (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b2775c303c019a7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-261249951038345230148216400325074256899427424181429669323679520043291243611360559257890531234785478139606316748489980599350368954104442358514871420550203 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G034082P05AtanSeries.lo) = N3.frac (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-261249951036057746560616208918440044483561568170795896874306448112255086894552993206145315788271697890597307912553371545577025666892907258427545569231813 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G034082P05AtanSeries.hi) = N3.frac (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G034082P05AtanShifted.lo = N3.frac (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88885d477cab5d1e
  have hBridge21 : q11EdgeS002G034082P05AtanShifted.hi = N3.frac (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1eaef8c9b74b833d
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G034082P05AtanSeries.lo) = q11EdgeS002G034082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G034082P05AtanSeries.hi) = q11EdgeS002G034082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G034082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_20e94d5b82baafdd : q11EdgeS002G034082P05AtanPositive.lo = N3.frac (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f45013e1321b94a : q11EdgeS002G034082P05AtanPositive.hi = N3.frac (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P05AtanPositive_exact : atanP q11EdgeS002G034082P05AtanMagnitude = q11EdgeS002G034082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P05AtanMagnitude q11EdgeS002G034082P05AtanReduced q11EdgeS002G034082P05AtanShifted q11EdgeS002G034082P05AtanPositive
    q11EdgeS002G034082P05AtanReduced_exact q11EdgeS002G034082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P05AtanMagnitude = N3.frac (18310725869123586761) (2423405381250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2423405381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2423405381249999999 rfl
  have hInt7 : (1 : Int) * 2423405381250000000 < (18310725869123586761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15887320487873586760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P05AtanShifted.lo = N3.frac (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88885d477cab5d1e
  have hBridge24 : q11EdgeS002G034082P05AtanShifted.hi = N3.frac (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1eaef8c9b74b833d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28911348578061616379309767312112333832897320689510592895486724607771347990767574391914428716893146636488733140186306419500706006751240965712648920182296166941832124747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P05AtanShifted.hi) = N3.frac (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28911348577843464944200819543468905424267272884696373652581534191324522521094545883097062232646029792749565735836288387666316213244096912130086060637250411048580277941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P05AtanShifted.lo) = N3.frac (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P05AtanPositive.lo = N3.frac (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20e94d5b82baafdd
  have hBridge46 : q11EdgeS002G034082P05AtanPositive.hi = N3.frac (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f45013e1321b94a
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P05AtanShifted.hi) = q11EdgeS002G034082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P05AtanShifted.lo) = q11EdgeS002G034082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P05AtanValue_exact : atanI q11EdgeS002G034082P05AtanArgument = q11EdgeS002G034082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P05AtanArgument q11EdgeS002G034082P05AtanMagnitude q11EdgeS002G034082P05AtanPositive q11EdgeS002G034082P05AtanValue
    q11EdgeS002G034082P05AtanMagnitude_exact q11EdgeS002G034082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P05AtanArgument = N3.frac (18310725869123586761) (2423405381250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2423405381250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2423405381249999999 rfl
  have hInt7 : (0 : Int) * 2423405381250000000 ≤ (18310725869123586761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18310725869123586761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P05AtanPositive.lo = N3.frac (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20e94d5b82baafdd
  have hBridge10 : q11EdgeS002G034082P05AtanPositive.hi = N3.frac (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f45013e1321b94a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1582430445080 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 94139971268195277121644290101454981337534690067620958304448502363094806134064580251347104983200590084176500036636698024910035152674608028107005435317645503177601056768 rfl
  have hInt13 : (316220003644805647920872226945239399269445654657709210406321250068608469050759185062821773459020416011311069073688944015527209462950825446961297877346789471335175808693 : Int) * 1099511627776 < ((1582430445080 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125577471620842019851143283673596856541286565145415956524380755834287803202085954683526626911322840917221006388931679050598486823065299490052121092682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P05AtanPositive.lo) = N3.frac (1582430445080) 1099511627776 := root129_rdn_cert (1582430445080 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1582430445082 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114282569105376993561084309925172203603055841516428364279472357872795145476244358577892922923277401728484432848845000168142515737832041920690663252381535917718963748863 rfl
  have hInt17 : (316220003645023799357079761928328014162939640331398688838620546761120479094576359862626052989948285529724605137511579202368586788585811385921403346770534764819223288139 : Int) * 1099511627776 ≤ (1582430445082 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105434873783660303411703263849879634275765413696608550549356900324587463859906176356980808971246029272913073576723376907366006237907865597468463275618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS002G034082P05AtanPositive.hi) = N3.frac (1582430445082) 1099511627776 := root129_rup_cert (1582430445082 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P05AtanValue.lo = N3.frac (197803805635) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G034082P05AtanValue.hi = N3.frac (791215222541) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582430445080 : Int) * 137438953472 = (197803805635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P05AtanPositive.lo) = q11EdgeS002G034082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582430445082 : Int) * 549755813888 = (791215222541 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P05AtanPositive.hi) = q11EdgeS002G034082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P05 : EV := ⟨⟨((-644227707917 : Rat) / 1099511627776), ((-322113853957 : Rat) / 549755813888)⟩, ⟨((927853707205 : Rat) / 2199023255552), ((927853707207 : Rat) / 2199023255552)⟩, ⟨((197803805635 : Rat) / 137438953472), ((791215222541 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G034082P05AtU_exact : edge q11EdgeS002G034082P05U q11EdgeS002G034082Y = q11EdgeS002G034082P05 := by
  refine q11Edge082_exact q11EdgeS002G034082P05U q11EdgeS002G034082Y q11EdgeS002G034082P05LogArgument q11EdgeS002G034082P05AtanArgument q11EdgeS002G034082P05LogValue q11EdgeS002G034082P05AtanValue q11EdgeS002G034082P05
    q11EdgeS002G034082P05LogArgument_exact q11EdgeS002G034082P05AtanArgument_exact q11EdgeS002G034082P05LogValue_exact q11EdgeS002G034082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P05U = N3.frac (238039436298606627893) (157461289213220222500) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (157461289213220222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157461289213220222499 rfl
  have hInt18 : (0 : Int) * 157461289213220222500 ≤ (238039436298606627893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238039436298606627893 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P05LogValue.lo = N3.frac (927853707205) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G034082P05LogValue.hi = N3.frac (927853707207) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (927853707205 : Int) * (2199023255552 : Int) = (927853707205 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) = N3.frac (927853707205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (927853707207 : Int) * (2199023255552 : Int) = (927853707207 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) = N3.frac (927853707207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P05AtanValue.lo = N3.frac (197803805635) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G034082P05AtanValue.hi = N3.frac (791215222541) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((927853707205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271169548347 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1271169548347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238039436298606627893 : Int) * (-1271169548347 : Int) * (346261036829070554359471800320000 : Int) = (-302588482728474264604165502242871 : Int) * 157461289213220222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302588482728474264604165502242871) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270516435022711370593337344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (197803805635 : Int) * (270516435022711370593337344 : Int) = (77895806138733061918359375 : Int) * 62984515685288089 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.lo) = N3.frac (77895806138733061918359375) (270516435022711370593337344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270516435022711370593337344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346261036829070554359471800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302588482728474264604165502242871 : Int) * 270516435022711370593337344 + (77895806138733061918359375 : Int) * 346261036829070554359471800320000) * (346261036829070554359471800320000 : Int) = (-202881850870895945348665502242871 : Int) * 346261036829070554359471800320000 * 270516435022711370593337344 := rfl
  have hBridge57 : ((q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.lo)) = N3.frac (-202881850870895945348665502242871) (346261036829070554359471800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((927853707207 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271169548345 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1271169548345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157461289213220222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238039436298606627893 : Int) * (-1271169548345 : Int) * (69252207365814110871894360064000 : Int) = (-60517696545599637146313657797417 : Int) * 157461289213220222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) - (1 : Rat))) = N3.frac (-60517696545599637146313657797417) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (791215222541 : Int) * (1082065740090845482373349376 : Int) = (311583224555326051047890625 : Int) * 62984515685288089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.hi) = N3.frac (311583224555326051047890625) (1082065740090845482373349376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082065740090845482373349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-60517696545599637146313657797417 : Int) * 1082065740090845482373349376 + (311583224555326051047890625 : Int) * 69252207365814110871894360064000) * (69252207365814110871894360064000 : Int) = (-40576370174058769879248657797417 : Int) * 69252207365814110871894360064000 * 1082065740090845482373349376 := rfl
  have hBridge77 : ((q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.hi)) = N3.frac (-40576370174058769879248657797417) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346261036829070554359471800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-644227707917 : Int) * 346261036829070554359471800320000 ≤ (-202881850870895945348665502242871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89560854649527758555435031855104 rfl
  have hInt80 : (-202881850870895945348665502242871 : Int) * 1099511627776 < ((-644227707917 : Int)+1) * 346261036829070554359471800320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256700182179542795804036768464895 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.lo))) = N3.frac (-644227707917) 1099511627776 := root129_rdn_cert (-644227707917 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69252207365814110871894360064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-644227707914 : Int)-1) * 69252207365814110871894360064000 < (-40576370174058769879248657797417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11810056343295079345272188305407 rfl
  have hInt84 : (-40576370174058769879248657797417 : Int) * 1099511627776 ≤ (-644227707914 : Int) * 69252207365814110871894360064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57442151022519031526622171758592 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.hi))) = N3.frac (-644227707914) 1099511627776 := root129_rup_cert (-644227707914 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P05.g.lo = N3.frac (-644227707917) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-644227707917 : Int) * 1099511627776 = (-644227707917 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.lo))) = q11EdgeS002G034082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P05.g.hi = N3.frac (-322113853957) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-644227707914 : Int) * 549755813888 = (-322113853957 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P05AtanValue.hi))) = q11EdgeS002G034082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P05.l.lo = N3.frac (927853707205) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927853707205 : Int) * 2199023255552 = (927853707205 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.lo) = q11EdgeS002G034082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P05.l.hi = N3.frac (927853707207) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (927853707207 : Int) * 2199023255552 = (927853707207 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P05LogValue.hi) = q11EdgeS002G034082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P05.a.lo = N3.frac (197803805635) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (197803805635 : Int) * 137438953472 = (197803805635 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G034082P05AtanValue.lo = q11EdgeS002G034082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P05.a.hi = N3.frac (791215222541) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791215222541 : Int) * 549755813888 = (791215222541 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G034082P05AtanValue.hi = q11EdgeS002G034082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P05_exact : edge (q11EdgeS002G034082X - pinnedEdge 5) q11EdgeS002G034082Y = q11EdgeS002G034082P05 := by
  rw [q11EdgeS002G034082P05U_exact]
  exact q11EdgeS002G034082P05AtU_exact

end Li2Lean.P0.Q11Data
end
