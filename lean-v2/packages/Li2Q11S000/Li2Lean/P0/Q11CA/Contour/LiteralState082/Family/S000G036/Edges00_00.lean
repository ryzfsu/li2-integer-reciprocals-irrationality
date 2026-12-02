/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082P00U : Rat := ((431217237590792058951 : Rat) / 200156827609215245000)
def q11EdgeS000G036082P00LogArgument : Rat := ((186112789928530741214717933693561859220401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082P00AtanArgument : Rat := ((47913026398976895439 : Rat) / 1425014330000000000)
theorem q11EdgeS000G036082P00U_exact : q11EdgeS000G036082X - pinnedEdge 0 = q11EdgeS000G036082P00U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (8 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (431217237590792058951 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 0) = N3.frac (431217237590792058951) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P00U = N3.frac (431217237590792058951) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431217237590792058951 : Int) * 200156827609215245000 = (431217237590792058951 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 0) = q11EdgeS000G036082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P00LogArgument_exact : q11EdgeS000G036082P00U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P00LogArgument := by
  have hBridge1 : q11EdgeS000G036082P00U = N3.frac (431217237590792058951) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431217237590792058951 : Int) * (431217237590792058951 : Int) * (40062755638585110169598444740410025000000 : Int) = (185948305995433607953817933693561859220401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082P00U * q11EdgeS000G036082P00U) = N3.frac (185948305995433607953817933693561859220401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00U ^ 2) = (q11EdgeS000G036082P00U * q11EdgeS000G036082P00U) := pow_two q11EdgeS000G036082P00U
  have hBridge8 : (q11EdgeS000G036082P00U ^ 2) = N3.frac (185948305995433607953817933693561859220401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((185948305995433607953817933693561859220401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (186112789928530741214717933693561859220401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P00U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (186112789928530741214717933693561859220401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P00LogArgument = N3.frac (186112789928530741214717933693561859220401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186112789928530741214717933693561859220401 : Int) * 40062755638585110169598444740410025000000 = (186112789928530741214717933693561859220401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082P00U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P00AtanArgument_exact : q11EdgeS000G036082P00U / q11EdgeS000G036082Y = q11EdgeS000G036082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P00U = N3.frac (431217237590792058951) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425014330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431217237590792058951 : Int) * 40031365521843049 * (1425014330000000000 : Int) = (47913026398976895439 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P00U / q11EdgeS000G036082Y) = N3.frac (47913026398976895439) (1425014330000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P00AtanArgument = N3.frac (47913026398976895439) (1425014330000000000) := rfl
  have hInt10 : (1425014330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1425014330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47913026398976895439 : Int) * 1425014330000000000 = (47913026398976895439 : Int) * 1425014330000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P00U / q11EdgeS000G036082Y) = q11EdgeS000G036082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P00LogK : Int := 2
def q11EdgeS000G036082P00LogDown : Rat := ((638476976129 : Rat) / 549755813888)
def q11EdgeS000G036082P00LogUp : Rat := ((1276953952259 : Rat) / 1099511627776)
def q11EdgeS000G036082P00LogY : Rat := ((88721162241 : Rat) / 1188232790017)
theorem q11EdgeS000G036082P00LogK_exact : logRed q11EdgeS000G036082P00LogArgument = q11EdgeS000G036082P00LogK := by
  have hBridge1 : q11EdgeS000G036082P00LogArgument = N3.frac (186112789928530741214717933693561859220401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5462569689681344536450369549163352939601 : Int) * 186112789928530741214717933693561859220401 + (-25376539105224875713425365087176024505180 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P00LogArgument.num = (186112789928530741214717933693561859220401 : Int) ∧ q11EdgeS000G036082P00LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (5462569689681344536450369549163352939601) (-25376539105224875713425365087176024505180) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186112789928530741214717933693561859220401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186112789928530741214717933693561859220401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186112789928530741214717933693561859220401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320502045108680881356787557923280200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186112789928530741214717933693561859220401 : Int) * 1 * (320502045108680881356787557923280200000000 : Int) = (186112789928530741214717933693561859220401 : Int) * 40062755638585110169598444740410025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P00LogArgument / pow2z (3 : Int)) = N3.frac (186112789928530741214717933693561859220401) (320502045108680881356787557923280200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320502045108680881356787557923280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320502045108680881356787557923280199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (186112789928530741214717933693561859220401 : Int) * 3 ≤ (4 : Int) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 723669810649131301782996430612435222338797 rfl
  have hBridge42 : (q11EdgeS000G036082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (320502045108680881356787557923280200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320502045108680881356787557923280199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186112789928530741214717933693561859220401 : Int) * 3 < (2 : Int) * 320502045108680881356787557923280200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82665720431769539069421314765874822338796 rfl
  have hBridge46 : (q11EdgeS000G036082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186112789928530741214717933693561859220401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G036082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS000G036082P00LogDown_exact : rdn (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK) = q11EdgeS000G036082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogArgument = N3.frac (186112789928530741214717933693561859220401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186112789928530741214717933693561859220401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (186112789928530741214717933693561859220401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK) = N3.frac (186112789928530741214717933693561859220401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160251022554340440678393778961640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276953952258 : Int) * 160251022554340440678393778961640100000000 ≤ (186112789928530741214717933693561859220401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100649680333996051801058733993712057458176 rfl
  have hInt18 : (186112789928530741214717933693561859220401 : Int) * 1099511627776 < ((1276953952258 : Int)+1) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59601342220344388877335044967928042541823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK)) = N3.frac (1276953952258) 1099511627776 := root129_rdn_cert (1276953952258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P00LogDown = N3.frac (638476976129) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276953952258 : Int) * 549755813888 = (638476976129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK)) = q11EdgeS000G036082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P00LogUp_exact : rup (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK) = q11EdgeS000G036082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogArgument = N3.frac (186112789928530741214717933693561859220401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160251022554340440678393778961640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186112789928530741214717933693561859220401 : Int) * 1 * (160251022554340440678393778961640100000000 : Int) = (186112789928530741214717933693561859220401 : Int) * 40062755638585110169598444740410025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK) = N3.frac (186112789928530741214717933693561859220401) (160251022554340440678393778961640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160251022554340440678393778961640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276953952259 : Int)-1) * 160251022554340440678393778961640100000000 < (186112789928530741214717933693561859220401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100649680333996051801058733993712057458175 rfl
  have hInt18 : (186112789928530741214717933693561859220401 : Int) * 1099511627776 ≤ (1276953952259 : Int) * 160251022554340440678393778961640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59601342220344388877335044967928042541824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK)) = N3.frac (1276953952259) 1099511627776 := root129_rup_cert (1276953952259 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P00LogUp = N3.frac (1276953952259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276953952259 : Int) * 1099511627776 = (1276953952259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P00LogArgument / pow2z q11EdgeS000G036082P00LogK)) = q11EdgeS000G036082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P00LogY_exact : logCoordinate q11EdgeS000G036082P00LogDown = q11EdgeS000G036082P00LogY := by
  have hBridge1 : q11EdgeS000G036082P00LogDown = N3.frac (638476976129) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638476976129 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88721162241 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P00LogDown - (1 : Rat)) = N3.frac (88721162241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638476976129 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188232790017 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P00LogDown + (1 : Rat)) = N3.frac (1188232790017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88721162241 : Int) * 549755813888 * (1188232790017 : Int) = (88721162241 : Int) * 549755813888 * (1188232790017 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P00LogDown - (1 : Rat)) / (q11EdgeS000G036082P00LogDown + (1 : Rat))) = N3.frac (88721162241) (1188232790017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P00LogDown = ((q11EdgeS000G036082P00LogDown - (1 : Rat)) / (q11EdgeS000G036082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P00LogDown = N3.frac (88721162241) (1188232790017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt23 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88721162241 : Int) * 1188232790017 = (88721162241 : Int) * 1188232790017 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P00LogDown = q11EdgeS000G036082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P00LogH0 : Rat := ((309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404 : Rat) / 308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695)
def q11EdgeS000G036082P00LogH1 : Rat := ((219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767 : Rat) / 655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765)
def q11EdgeS000G036082P00LogH2 : Rat := ((31083892603838630348063929912365974730629715488948339764630087687308058784 : Rat) / 154800331535602444266440889021836079774431086145480092103322465972467466295)
def q11EdgeS000G036082P00LogH3 : Rat := ((3146215276818303144878767217500907459558793466705 : Rat) / 21927989596197805661953958018526324440182080798731)
def q11EdgeS000G036082P00LogH4 : Rat := ((15601711797651968760741908 : Rat) / 139777819163886817471168611)
def q11EdgeS000G036082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P00LogP1 : Rat := ((7871444629393844142081 : Rat) / 1411897163271584014860289)
def q11EdgeS000G036082P00LogP2 : Rat := ((61959640553613192354848313874149518915010561 : Rat) / 1993453599654345969268541638047847676380189163521)
def q11EdgeS000G036082P00LogP3 : Rat := ((487711879874911590982599545982099274905147614542328085350099517441 : Rat) / 2814551482465498986662561618578837814080565202645092583696772108590317569)
def q11EdgeS000G036082P00LogP4 : Rat := ((3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721 : Rat) / 3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441)
def q11EdgeS000G036082P00LogP5 : Rat := ((30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401 : Rat) / 5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449)
def q11EdgeS000G036082P00LogP6 : Rat := ((237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481 : Rat) / 7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761)
theorem q11EdgeS000G036082P00LogH6_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 6 0 = q11EdgeS000G036082P00LogH6 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P00LogH5_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 5 1 = q11EdgeS000G036082P00LogH5 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7871444629393844142081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411897163271584014860289 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH6)) = q11EdgeS000G036082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 5 0 q11EdgeS000G036082P00LogH6 q11EdgeS000G036082P00LogH5 q11EdgeS000G036082P00LogH6_exact hBridge32
theorem q11EdgeS000G036082P00LogH4_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 4 2 = q11EdgeS000G036082P00LogH4 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH4 = N3.frac (15601711797651968760741908) (139777819163886817471168611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15530868795987424163463179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7871444629393844142081 : Int) * (1 : Int) * (15530868795987424163463179 : Int) = (7871444629393844142081 : Int) * 1411897163271584014860289 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH5) = N3.frac (7871444629393844142081) (15530868795987424163463179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15530868795987424163463179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139777819163886817471168611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15530868795987424163463179 + (7871444629393844142081 : Int) * 9) * (139777819163886817471168611 : Int) = (15601711797651968760741908 : Int) * 9 * 15530868795987424163463179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH5)) = N3.frac (15601711797651968760741908) (139777819163886817471168611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139777819163886817471168611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139777819163886817471168611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15601711797651968760741908 : Int) * 139777819163886817471168611 = (15601711797651968760741908 : Int) * 139777819163886817471168611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH5)) = q11EdgeS000G036082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 4 1 q11EdgeS000G036082P00LogH5 q11EdgeS000G036082P00LogH4 q11EdgeS000G036082P00LogH5_exact hBridge32
theorem q11EdgeS000G036082P00LogH3_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 3 3 = q11EdgeS000G036082P00LogH3 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH3 = N3.frac (3146215276818303144878767217500907459558793466705) (21927989596197805661953958018526324440182080798731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P00LogH4 = N3.frac (15601711797651968760741908) (139777819163886817471168611) := rfl
  have hInt19 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139777819163886817471168611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21927989596197805661953958018526324440182080798731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7871444629393844142081 : Int) * (15601711797651968760741908 : Int) * (21927989596197805661953958018526324440182080798731 : Int) = (13645334504330907456773214854289682389924781172 : Int) * 1411897163271584014860289 * 139777819163886817471168611 := rfl
  have hBridge23 : ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH4) = N3.frac (13645334504330907456773214854289682389924781172) (21927989596197805661953958018526324440182080798731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21927989596197805661953958018526324440182080798731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21927989596197805661953958018526324440182080798731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21927989596197805661953958018526324440182080798731 + (13645334504330907456773214854289682389924781172 : Int) * 7) * (21927989596197805661953958018526324440182080798731 : Int) = (3146215276818303144878767217500907459558793466705 : Int) * 7 * 21927989596197805661953958018526324440182080798731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH4)) = N3.frac (3146215276818303144878767217500907459558793466705) (21927989596197805661953958018526324440182080798731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21927989596197805661953958018526324440182080798731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21927989596197805661953958018526324440182080798731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3146215276818303144878767217500907459558793466705 : Int) * 21927989596197805661953958018526324440182080798731 = (3146215276818303144878767217500907459558793466705 : Int) * 21927989596197805661953958018526324440182080798731 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH4)) = q11EdgeS000G036082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 3 2 q11EdgeS000G036082P00LogH4 q11EdgeS000G036082P00LogH3 q11EdgeS000G036082P00LogH4_exact hBridge32
theorem q11EdgeS000G036082P00LogH2_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 2 4 = q11EdgeS000G036082P00LogH2 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH2 = N3.frac (31083892603838630348063929912365974730629715488948339764630087687308058784) (154800331535602444266440889021836079774431086145480092103322465972467466295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P00LogH3 = N3.frac (3146215276818303144878767217500907459558793466705) (21927989596197805661953958018526324440182080798731) := rfl
  have hInt19 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21927989596197805661953958018526324440182080798731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30960066307120488853288177804367215954886217229096018420664493194493493259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7871444629393844142081 : Int) * (3146215276818303144878767217500907459558793466705 : Int) * (30960066307120488853288177804367215954886217229096018420664493194493493259 : Int) = (24765259343628298955150421599751755148699651970464268793118898562913105 : Int) * 1411897163271584014860289 * 21927989596197805661953958018526324440182080798731 := rfl
  have hBridge23 : ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH3) = N3.frac (24765259343628298955150421599751755148699651970464268793118898562913105) (30960066307120488853288177804367215954886217229096018420664493194493493259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30960066307120488853288177804367215954886217229096018420664493194493493259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154800331535602444266440889021836079774431086145480092103322465972467466295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30960066307120488853288177804367215954886217229096018420664493194493493259 + (24765259343628298955150421599751755148699651970464268793118898562913105 : Int) * 5) * (154800331535602444266440889021836079774431086145480092103322465972467466295 : Int) = (31083892603838630348063929912365974730629715488948339764630087687308058784 : Int) * 5 * 30960066307120488853288177804367215954886217229096018420664493194493493259 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH3)) = N3.frac (31083892603838630348063929912365974730629715488948339764630087687308058784) (154800331535602444266440889021836079774431086145480092103322465972467466295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154800331535602444266440889021836079774431086145480092103322465972467466295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154800331535602444266440889021836079774431086145480092103322465972467466295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31083892603838630348063929912365974730629715488948339764630087687308058784 : Int) * 154800331535602444266440889021836079774431086145480092103322465972467466295 = (31083892603838630348063929912365974730629715488948339764630087687308058784 : Int) * 154800331535602444266440889021836079774431086145480092103322465972467466295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH3)) = q11EdgeS000G036082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 2 3 q11EdgeS000G036082P00LogH3 q11EdgeS000G036082P00LogH2 q11EdgeS000G036082P00LogH3_exact hBridge32
theorem q11EdgeS000G036082P00LogH1_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 1 5 = q11EdgeS000G036082P00LogH1 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH1 = N3.frac (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767) (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P00LogH2 = N3.frac (31083892603838630348063929912365974730629715488948339764630087687308058784) (154800331535602444266440889021836079774431086145480092103322465972467466295) := rfl
  have hInt19 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154800331535602444266440889021836079774431086145480092103322465972467466295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218562148968617820095796225455651399394371872638682495488494508620209792772364929994793872241459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7871444629393844142081 : Int) * (31083892603838630348063929912365974730629715488948339764630087687308058784 : Int) * (218562148968617820095796225455651399394371872638682495488494508620209792772364929994793872241459255 : Int) = (244675139497140620651080988234124921371442086603960703268394604209590085137260714940141996089504 : Int) * 1411897163271584014860289 * 154800331535602444266440889021836079774431086145480092103322465972467466295 := rfl
  have hBridge23 : ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH2) = N3.frac (244675139497140620651080988234124921371442086603960703268394604209590085137260714940141996089504) (218562148968617820095796225455651399394371872638682495488494508620209792772364929994793872241459255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218562148968617820095796225455651399394371872638682495488494508620209792772364929994793872241459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 218562148968617820095796225455651399394371872638682495488494508620209792772364929994793872241459255 + (244675139497140620651080988234124921371442086603960703268394604209590085137260714940141996089504 : Int) * 3) * (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 : Int) = (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767 : Int) * 3 * 218562148968617820095796225455651399394371872638682495488494508620209792772364929994793872241459255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH2)) = N3.frac (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767) (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767 : Int) * 655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 = (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767 : Int) * 655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH2)) = q11EdgeS000G036082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 1 4 q11EdgeS000G036082P00LogH2 q11EdgeS000G036082P00LogH1 q11EdgeS000G036082P00LogH2_exact hBridge32
theorem q11EdgeS000G036082P00LogH0_exact : hsum (q11EdgeS000G036082P00LogY ^ 2) 0 6 = q11EdgeS000G036082P00LogH0 := by
  have hBridge1 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt2 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge6 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge8 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P00LogH0 = N3.frac (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404) (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P00LogH1 = N3.frac (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767) (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765) := rfl
  have hInt19 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7871444629393844142081 : Int) * (219296174387109241957749468420353774158486198898494377598299692432838563027776712139614298229727767 : Int) * (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) = (575392564708675641035908301169824972706414406517379569821230092960207819259869483383297876965817376954947150814766287709 : Int) * 1411897163271584014860289 * 655686446905853460287388676366954198183115617916047486465483525860629378317094789984381616724377765 := rfl
  have hBridge23 : ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH1) = N3.frac (575392564708675641035908301169824972706414406517379569821230092960207819259869483383297876965817376954947150814766287709) (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 + (575392564708675641035908301169824972706414406517379569821230092960207819259869483383297876965817376954947150814766287709 : Int) * 1) * (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) = (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404 : Int) * 1 * 308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH1)) = N3.frac (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404) (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404 : Int) * 308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 = (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404 : Int) * 308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P00LogY ^ 2) * q11EdgeS000G036082P00LogH1)) = q11EdgeS000G036082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 0 5 q11EdgeS000G036082P00LogH1 q11EdgeS000G036082P00LogH0 q11EdgeS000G036082P00LogH1_exact hBridge32
theorem q11EdgeS000G036082P00LogP0_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P00LogP0 := by
  have hBridge1 : q11EdgeS000G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P00LogP1_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P00LogP1 := by
  have hBridge1 : q11EdgeS000G036082P00LogP1 = N3.frac (7871444629393844142081) (1411897163271584014860289) := rfl
  have hBridge2 : q11EdgeS000G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt4 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge8 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge10 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7871444629393844142081 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1 * 1411897163271584014860289 := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogP0 * (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7871444629393844142081 : Int) * 1411897163271584014860289 = (7871444629393844142081 : Int) * 1411897163271584014860289 := rfl
  have hBridge19 : (q11EdgeS000G036082P00LogP0 * (q11EdgeS000G036082P00LogY ^ 2)) = q11EdgeS000G036082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 0 q11EdgeS000G036082P00LogP0 q11EdgeS000G036082P00LogP1 q11EdgeS000G036082P00LogP0_exact hBridge19
theorem q11EdgeS000G036082P00LogP2_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P00LogP2 := by
  have hBridge1 : q11EdgeS000G036082P00LogP2 = N3.frac (61959640553613192354848313874149518915010561) (1993453599654345969268541638047847676380189163521) := rfl
  have hBridge2 : q11EdgeS000G036082P00LogP1 = N3.frac (7871444629393844142081) (1411897163271584014860289) := rfl
  have hBridge3 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt4 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge8 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge10 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge9.trans hBridge8
  have hInt11 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1993453599654345969268541638047847676380189163521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7871444629393844142081 : Int) * (7871444629393844142081 : Int) * (1993453599654345969268541638047847676380189163521 : Int) = (61959640553613192354848313874149518915010561 : Int) * 1411897163271584014860289 * 1411897163271584014860289 := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogP1 * (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (61959640553613192354848313874149518915010561) (1993453599654345969268541638047847676380189163521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1993453599654345969268541638047847676380189163521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1993453599654345969268541638047847676380189163521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61959640553613192354848313874149518915010561 : Int) * 1993453599654345969268541638047847676380189163521 = (61959640553613192354848313874149518915010561 : Int) * 1993453599654345969268541638047847676380189163521 := rfl
  have hBridge19 : (q11EdgeS000G036082P00LogP1 * (q11EdgeS000G036082P00LogY ^ 2)) = q11EdgeS000G036082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 1 q11EdgeS000G036082P00LogP1 q11EdgeS000G036082P00LogP2 q11EdgeS000G036082P00LogP1_exact hBridge19
theorem q11EdgeS000G036082P00LogP3_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P00LogP3 := by
  have hBridge1 : q11EdgeS000G036082P00LogP3 = N3.frac (487711879874911590982599545982099274905147614542328085350099517441) (2814551482465498986662561618578837814080565202645092583696772108590317569) := rfl
  have hBridge2 : q11EdgeS000G036082P00LogP2 = N3.frac (61959640553613192354848313874149518915010561) (1993453599654345969268541638047847676380189163521) := rfl
  have hBridge3 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt4 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge8 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge10 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge9.trans hBridge8
  have hInt11 : (1993453599654345969268541638047847676380189163521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2814551482465498986662561618578837814080565202645092583696772108590317569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61959640553613192354848313874149518915010561 : Int) * (7871444629393844142081 : Int) * (2814551482465498986662561618578837814080565202645092583696772108590317569 : Int) = (487711879874911590982599545982099274905147614542328085350099517441 : Int) * 1993453599654345969268541638047847676380189163521 * 1411897163271584014860289 := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogP2 * (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (487711879874911590982599545982099274905147614542328085350099517441) (2814551482465498986662561618578837814080565202645092583696772108590317569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2814551482465498986662561618578837814080565202645092583696772108590317569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2814551482465498986662561618578837814080565202645092583696772108590317569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (487711879874911590982599545982099274905147614542328085350099517441 : Int) * 2814551482465498986662561618578837814080565202645092583696772108590317569 = (487711879874911590982599545982099274905147614542328085350099517441 : Int) * 2814551482465498986662561618578837814080565202645092583696772108590317569 := rfl
  have hBridge19 : (q11EdgeS000G036082P00LogP2 * (q11EdgeS000G036082P00LogY ^ 2)) = q11EdgeS000G036082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 2 q11EdgeS000G036082P00LogP2 q11EdgeS000G036082P00LogP3 q11EdgeS000G036082P00LogP2_exact hBridge19
theorem q11EdgeS000G036082P00LogP4_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P00LogP4 := by
  have hBridge1 : q11EdgeS000G036082P00LogP4 = N3.frac (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721) (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441) := rfl
  have hBridge2 : q11EdgeS000G036082P00LogP3 = N3.frac (487711879874911590982599545982099274905147614542328085350099517441) (2814551482465498986662561618578837814080565202645092583696772108590317569) := rfl
  have hBridge3 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt4 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge8 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge10 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge9.trans hBridge8
  have hInt11 : (2814551482465498986662561618578837814080565202645092583696772108590317569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487711879874911590982599545982099274905147614542328085350099517441 : Int) * (7871444629393844142081 : Int) * (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 : Int) = (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721 : Int) * 2814551482465498986662561618578837814080565202645092583696772108590317569 * 1411897163271584014860289 := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogP3 * (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721) (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721 : Int) * 3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 = (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721 : Int) * 3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 := rfl
  have hBridge19 : (q11EdgeS000G036082P00LogP3 * (q11EdgeS000G036082P00LogY ^ 2)) = q11EdgeS000G036082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 3 q11EdgeS000G036082P00LogP3 q11EdgeS000G036082P00LogP4 q11EdgeS000G036082P00LogP3_exact hBridge19
theorem q11EdgeS000G036082P00LogP5_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P00LogP5 := by
  have hBridge1 : q11EdgeS000G036082P00LogP5 = N3.frac (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401) (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449) := rfl
  have hBridge2 : q11EdgeS000G036082P00LogP4 = N3.frac (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721) (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441) := rfl
  have hBridge3 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt4 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge8 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge10 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge9.trans hBridge8
  have hInt11 : (3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3838997057532948501601874313824898561583418674449760735484981315411592563363522741534721 : Int) * (7871444629393844142081 : Int) * (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 : Int) = (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401 : Int) * 3973857253974869456287204099193661807170397684339681736154445611276541686770271454450797677117441 * 1411897163271584014860289 := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogP4 * (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401) (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401 : Int) * 5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 = (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401 : Int) * 5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 := rfl
  have hBridge19 : (q11EdgeS000G036082P00LogP4 * (q11EdgeS000G036082P00LogY ^ 2)) = q11EdgeS000G036082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 4 q11EdgeS000G036082P00LogP4 q11EdgeS000G036082P00LogP5 q11EdgeS000G036082P00LogP4_exact hBridge19
theorem q11EdgeS000G036082P00LogP6_exact : (q11EdgeS000G036082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P00LogP6 := by
  have hBridge1 : q11EdgeS000G036082P00LogP6 = N3.frac (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481) (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761) := rfl
  have hBridge2 : q11EdgeS000G036082P00LogP5 = N3.frac (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401) (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449) := rfl
  have hBridge3 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hInt4 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge8 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge10 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge9.trans hBridge8
  have hInt11 : (5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30218452770776497976043218964893802872395584392099541144422046136964737246852736794892661078333184297518694401 : Int) * (7871444629393844142081 : Int) * (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 : Int) = (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481 : Int) * 5610677784133324766143434166082764588901468912342012879117466247249363740171919615089850752048380823651335859037860200449 * 1411897163271584014860289 := rfl
  have hBridge15 : (q11EdgeS000G036082P00LogP5 * (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481) (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481 : Int) * 7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 = (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481 : Int) * 7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 := rfl
  have hBridge19 : (q11EdgeS000G036082P00LogP5 * (q11EdgeS000G036082P00LogY ^ 2)) = q11EdgeS000G036082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00LogY ^ 2) 5 q11EdgeS000G036082P00LogP5 q11EdgeS000G036082P00LogP6 q11EdgeS000G036082P00LogP5_exact hBridge19
def q11EdgeS000G036082P00LogPositive : QI := ⟨((844373127597 : Rat) / 549755813888), ((422186563799 : Rat) / 274877906944)⟩
theorem q11EdgeS000G036082P00LogPositive_exact : logPos q11EdgeS000G036082P00LogArgument q11EdgeS000G036082P00LogK = q11EdgeS000G036082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P00LogArgument q11EdgeS000G036082P00LogK q11EdgeS000G036082P00LogDown q11EdgeS000G036082P00LogUp q11EdgeS000G036082P00LogY q11EdgeS000G036082P00LogH0 q11EdgeS000G036082P00LogP6 q11EdgeS000G036082P00LogPositive
    q11EdgeS000G036082P00LogDown_exact q11EdgeS000G036082P00LogUp_exact q11EdgeS000G036082P00LogY_exact q11EdgeS000G036082P00LogH0_exact q11EdgeS000G036082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00LogDown = N3.frac (638476976129) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082P00LogUp = N3.frac (1276953952259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P00LogY = N3.frac (88721162241) (1188232790017) := rfl
  have hBridge7 : q11EdgeS000G036082P00LogH0 = N3.frac (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404) (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695) := rfl
  have hBridge8 : q11EdgeS000G036082P00LogP6 = N3.frac (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481) (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638476976129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638476976128 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188232790017 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188232790016 rfl
  have hInt15 : (0 : Int) * 1188232790017 ≤ (88721162241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88721162241 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G036082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88721162241 : Int) * (309162670692041537778924787435721877362287204585328087921281873691675213528715448313325089239626762677778419397897077312404 : Int) * (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) = (27429271465329473020795116856621119040412588212853252416678361552491586230559481402129565044604729337820782752849368130453515525737364 : Int) * 1188232790017 * 308587278127332862137888879134552052389580790178810708351460643598715005709455578829941791362660945300823472247082311024695 := rfl
  have hBridge21 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0) = N3.frac (27429271465329473020795116856621119040412588212853252416678361552491586230559481402129565044604729337820782752849368130453515525737364) (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (27429271465329473020795116856621119040412588212853252416678361552491586230559481402129565044604729337820782752849368130453515525737364 : Int) * (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) = (54858542930658946041590233713242238080825176425706504833356723104983172461118962804259130089209458675641565505698736260907031051474728 : Int) * 1 * 366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) = N3.frac (54858542930658946041590233713242238080825176425706504833356723104983172461118962804259130089209458675641565505698736260907031051474728) (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9412823749057815295673395068128407940859124217130514723986380925490929712922977871584841895427587046265308074986146756556920797283940048976126483124254375937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88721162241 : Int) * (237862877771120193759476453786656638639509223776060335626784506070379941043530699360444813716894493576049898376972933082421063188481 : Int) * (9412823749057815295673395068128407940859124217130514723986380925490929712922977871584841895427587046265308074986146756556920797283940048976126483124254375937 : Int) = (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * 1188232790017 * 7921700047448738049777911381558645126577113942444479912866926325919849397004387020691263128730722515305175000452528146062378752231605736270069761 := rfl
  have hBridge31 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) = N3.frac (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921) (9412823749057815295673395068128407940859124217130514723986380925490929712922977871584841895427587046265308074986146756556920797283940048976126483124254375937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188232790017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88721162241 : Int) * (88721162241 : Int) * (1411897163271584014860289 : Int) = (7871444629393844142081 : Int) * 1188232790017 * 1188232790017 := rfl
  have hBridge36 : (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) = N3.frac (7871444629393844142081) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G036082P00LogY ^ 2) = (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogY) := pow_two q11EdgeS000G036082P00LogY
  have hBridge38 : (q11EdgeS000G036082P00LogY ^ 2) = N3.frac (7871444629393844142081) (1411897163271584014860289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411897163271584014860289 - (7871444629393844142081 : Int) * 1) * (1411897163271584014860289 : Int) = (1404025718642190170718208 : Int) * 1 * 1411897163271584014860289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2)) = N3.frac (1404025718642190170718208) (1411897163271584014860289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9412823749057815295673395068128407940859124217130514723986380925490929712922977871584841895427587046265308074986146756556920797283940048976126483124254375937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411897163271584014860289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9360346470347751070214937850679918847476890468015121991979192242725294532424824299073246030221129064454870337752900297542958016758893883160532733754462961664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404025718642190170718208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * 1411897163271584014860289 * (9360346470347751070214937850679918847476890468015121991979192242725294532424824299073246030221129064454870337752900297542958016758893883160532733754462961664 : Int) = (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * 9412823749057815295673395068128407940859124217130514723986380925490929712922977871584841895427587046265308074986146756556920797283940048976126483124254375937 * (1404025718642190170718208 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))) = N3.frac (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921) (9360346470347751070214937850679918847476890468015121991979192242725294532424824299073246030221129064454870337752900297542958016758893883160532733754462961664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9360346470347751070214937850679918847476890468015121991979192242725294532424824299073246030221129064454870337752900297542958016758893883160532733754462961664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * (4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 : Int) = (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * 1 * 9360346470347751070214937850679918847476890468015121991979192242725294532424824299073246030221129064454870337752900297542958016758893883160532733754462961664 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2)))) = N3.frac (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921) (4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G036082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G036082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G036082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G036082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276953952259 : Int) * 549755813888 - (638476976129 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G036082P00LogUp - q11EdgeS000G036082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276953952258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638476976129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276953952258 : Int) = (1 : Int) * 1099511627776 * (638476976129 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G036082P00LogUp - q11EdgeS000G036082P00LogDown) / q11EdgeS000G036082P00LogDown) = N3.frac (1) (1276953952258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((54858542930658946041590233713242238080825176425706504833356723104983172461118962804259130089209458675641565505698736260907031051474728 : Int) * 4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 - (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * 366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815) * (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) = (38511402580939773298676157112422932980681037139668488852886403413194198411381605958650878080390766669551864728682541775007487421294918356989555489764676698057 : Int) * 366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 * 4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) = N3.frac (38511402580939773298676157112422932980681037139668488852886403413194198411381605958650878080390766669551864728682541775007487421294918356989555489764676698057) (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G036082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38511402580939773298676157112422932980681037139668488852886403413194198411381605958650878080390766669551864728682541775007487421294918356989555489764676698057 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760) * (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 : Int) = (37704160657420886886831525522669153541520378462510467495538920070439614972427756940274756481224320143656124206832074021557558123468054277290394755588257274224015644850617209 : Int) * 257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogK : Rat) * L2.lo)) = N3.frac (37704160657420886886831525522669153541520378462510467495538920070439614972427756940274756481224320143656124206832074021557558123468054277290394755588257274224015644850617209) (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((54858542930658946041590233713242238080825176425706504833356723104983172461118962804259130089209458675641565505698736260907031051474728 : Int) * 4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 + (21103470969842707174845866187625302437695607355251823688948860588215228113835102021422219255703618607240255305814978174471115372220935563345921 : Int) * 366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815) * (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) = (38511402580942094680482839810212166025961675922936635369695481113799982786046309633743399941613123113669992126729338203091127068894110179680499792676644749367 : Int) * 366673522452992685764953726220365681556385134135195720299372163160471602590190486911227415128561527312000099795752182816721498036469815 * 4680173235173875535107468925339959423738445234007560995989596121362647266212412149536623015110564532227435168876450148771479008379446941580266366877231480832 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) = N3.frac (38511402580942094680482839810212166025961675922936635369695481113799982786046309633743399941613123113669992126729338203091127068894110179680499792676644749367) (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276953952258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38511402580942094680482839810212166025961675922936635369695481113799982786046309633743399941613123113669992126729338203091127068894110179680499792676644749367 : Int) * 1276953952258 + (1 : Int) * 257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760) * (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) = (38511402581143675581250164646396189193586611384241649709675159688039338532620005829975281801669959952479052913331431158863478032723669475169365849728314540087 : Int) * 257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 * 1276953952258 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogUp - q11EdgeS000G036082P00LogDown) / q11EdgeS000G036082P00LogDown)) = N3.frac (38511402581143675581250164646396189193586611384241649709675159688039338532620005829975281801669959952479052913331431158863478032723669475169365849728314540087) (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G036082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38511402581143675581250164646396189193586611384241649709675159688039338532620005829975281801669959952479052913331431158863478032723669475169365849728314540087 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760) * (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 : Int) = (37704160657440332523875366559450691791658412885037833789770333458747755901725896077988598388779190617458329933103803632229651369928507371252556110691309127938370093203096711 : Int) * 257409527934563154430910790893697768305614487870415854779427786674945599641682668224514265831081049272508934288204758182431345460869581786914650178247731445760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogUp - q11EdgeS000G036082P00LogDown) / q11EdgeS000G036082P00LogDown)) + ((q11EdgeS000G036082P00LogK : Rat) * L2.hi)) = N3.frac (37704160657440332523875366559450691791658412885037833789770333458747755901725896077988598388779190617458329933103803632229651369928507371252556110691309127938370093203096711) (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688746255194 : Int) * 24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 ≤ (37704160657420886886831525522669153541520378462510467495538920070439614972427756940274756481224320143656124206832074021557558123468054277290394755588257274224015644850617209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16295905689684614830190471898120467356125682092219757475744758976245861287954109238437946323326260541806683161339322244573745680233098185376553561197304940992439825867997184 rfl
  have hInt114 : (37704160657420886886831525522669153541520378462510467495538920070439614972427756940274756481224320143656124206832074021557558123468054277290394755588257274224015644850617209 : Int) * 1099511627776 < ((1688746255194 : Int)+1) * 24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8252579869260388148221278026891908313889127313146744788223497657030658453264712117812269763164470628133210016475615173642134280863625541555461874808071059007560174132002815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogK : Rat) * L2.lo))) = N3.frac (1688746255194) 1099511627776 := root129_rdn_cert (1688746255194 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688746255196 : Int)-1) * 24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 < (37704160657440332523875366559450691791658412885037833789770333458747755901725896077988598388779190617458329933103803632229651369928507371252556110691309127938370093203096711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13128124169954554878835331487584976288295550763431548623620102187975634062214634944568276923939111324124501904536371619346997471967883358963046027996020186053698475561844735 rfl
  have hInt118 : (37704160657440332523875366559450691791658412885037833789770333458747755901725896077988598388779190617458329933103803632229651369928507371252556110691309127938370093203096711 : Int) * 1099511627776 ≤ (1688746255196 : Int) * 24548485558945002978411749925012375670014809405366502263968256633276519741218821356250216086490731169939893177814937418215879961096723726932015436005376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11420361388990448099576418437427399381719258641934953640348154445300885679004186411681939162551619845815391273278565798868882489128840367968969408009355813946301524438155264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogUp - q11EdgeS000G036082P00LogDown) / q11EdgeS000G036082P00LogDown)) + ((q11EdgeS000G036082P00LogK : Rat) * L2.hi))) = N3.frac (1688746255196) 1099511627776 := root129_rup_cert (1688746255196 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G036082P00LogPositive.lo = N3.frac (844373127597) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G036082P00LogPositive.hi = N3.frac (422186563799) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688746255194 : Int) * 549755813888 = (844373127597 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogK : Rat) * L2.lo))) = q11EdgeS000G036082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688746255196 : Int) * 274877906944 = (422186563799 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082P00LogY * q11EdgeS000G036082P00LogP6) / ((1 : Rat) - (q11EdgeS000G036082P00LogY ^ 2))))) + ((q11EdgeS000G036082P00LogUp - q11EdgeS000G036082P00LogDown) / q11EdgeS000G036082P00LogDown)) + ((q11EdgeS000G036082P00LogK : Rat) * L2.hi))) = q11EdgeS000G036082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G036082P00LogValue : QI := ⟨((844373127597 : Rat) / 549755813888), ((422186563799 : Rat) / 274877906944)⟩
theorem q11EdgeS000G036082P00LogValue_exact : logI q11EdgeS000G036082P00LogArgument = q11EdgeS000G036082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P00LogArgument q11EdgeS000G036082P00LogK q11EdgeS000G036082P00LogPositive q11EdgeS000G036082P00LogValue q11EdgeS000G036082P00LogK_exact q11EdgeS000G036082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00LogArgument = N3.frac (186112789928530741214717933693561859220401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (186112789928530741214717933693561859220401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186112789928530741214717933693561859220400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P00LogPositive.lo = N3.frac (844373127597) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G036082P00LogPositive.hi = N3.frac (422186563799) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G036082P00LogValue.lo = N3.frac (844373127597) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G036082P00LogValue.hi = N3.frac (422186563799) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844373127597 : Int) * 549755813888 = (844373127597 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G036082P00LogPositive.lo = q11EdgeS000G036082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422186563799 : Int) * 274877906944 = (422186563799 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G036082P00LogPositive.hi = q11EdgeS000G036082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P00AtanMagnitude : Rat := ((47913026398976895439 : Rat) / 1425014330000000000)
def q11EdgeS000G036082P00AtanReduced : Rat := ((1425014330000000000 : Rat) / 47913026398976895439)
def q11EdgeS000G036082P00AtanRatio : Rat := ((1425014330000000000 : Rat) / 47913026398976895439)
def q11EdgeS000G036082P00AtanDown : Rat := ((2043833305 : Rat) / 68719476736)
def q11EdgeS000G036082P00AtanUp : Rat := ((32701332881 : Rat) / 1099511627776)
def q11EdgeS000G036082P00AtanIndex : Nat := 0
theorem q11EdgeS000G036082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P00AtanArgument = q11EdgeS000G036082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P00AtanArgument = N3.frac (47913026398976895439) (1425014330000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1425014330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425014329999999999 rfl
  have hInt5 : (0 : Int) * 1425014330000000000 ≤ (47913026398976895439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47913026398976895439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P00AtanMagnitude = N3.frac (47913026398976895439) (1425014330000000000) := rfl
  have hInt8 : (1425014330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1425014330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47913026398976895439 : Int) * 1425014330000000000 = (47913026398976895439 : Int) * 1425014330000000000 := rfl
  have hBridge11 : q11EdgeS000G036082P00AtanArgument = q11EdgeS000G036082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P00AtanMagnitude = q11EdgeS000G036082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P00AtanMagnitude = N3.frac (47913026398976895439) (1425014330000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1425014330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425014329999999999 rfl
  have hInt5 : (1 : Int) * 1425014330000000000 < (47913026398976895439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46488012068976895438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1425014330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1425014330000000000 * (47913026398976895439 : Int) = (1425014330000000000 : Int) * 1 * (47913026398976895439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P00AtanMagnitude) = N3.frac (1425014330000000000) (47913026398976895439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P00AtanReduced = N3.frac (1425014330000000000) (47913026398976895439) := rfl
  have hInt14 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1425014330000000000 : Int) * 47913026398976895439 = (1425014330000000000 : Int) * 47913026398976895439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P00AtanMagnitude) = q11EdgeS000G036082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P00AtanIndex_exact : atIdx q11EdgeS000G036082P00AtanReduced = q11EdgeS000G036082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P00AtanReduced = N3.frac (1425014330000000000) (47913026398976895439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (47913026398976895439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47913026398976895438 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1425014330000000000 : Int) * 8 < (1 : Int) * 47913026398976895439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36512911758976895438 rfl
  have hBridge13 : q11EdgeS000G036082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P00AtanIndex]
theorem q11EdgeS000G036082P00AtanRatio_exact : (q11EdgeS000G036082P00AtanReduced - (q11EdgeS000G036082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P00AtanReduced * ((q11EdgeS000G036082P00AtanIndex : Rat) / 4)) = q11EdgeS000G036082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P00AtanReduced = N3.frac (1425014330000000000) (47913026398976895439) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1425014330000000000 : Int) * 1 - (0 : Int) * 47913026398976895439) * (47913026398976895439 : Int) = (1425014330000000000 : Int) * 47913026398976895439 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P00AtanReduced - ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1425014330000000000) (47913026398976895439) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1425014330000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 47913026398976895439 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P00AtanReduced * ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P00AtanReduced * ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1425014330000000000 : Int) * 1 * (47913026398976895439 : Int) = (1425014330000000000 : Int) * 47913026398976895439 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P00AtanReduced - ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P00AtanReduced * ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1425014330000000000) (47913026398976895439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P00AtanRatio = N3.frac (1425014330000000000) (47913026398976895439) := rfl
  have hInt35 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (47913026398976895439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1425014330000000000 : Int) * 47913026398976895439 = (1425014330000000000 : Int) * 47913026398976895439 := rfl
  have hBridge38 : ((q11EdgeS000G036082P00AtanReduced - ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P00AtanReduced * ((q11EdgeS000G036082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P00AtanDown_exact : rdn q11EdgeS000G036082P00AtanRatio = q11EdgeS000G036082P00AtanDown := by
  have hBridge1 : q11EdgeS000G036082P00AtanRatio = N3.frac (1425014330000000000) (47913026398976895439) := rfl
  have hInt2 : 0 < (47913026398976895439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32701332880 : Int) * 47913026398976895439 ≤ (1425014330000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21254880900307265680 rfl
  have hInt4 : (1425014330000000000 : Int) * 1099511627776 < ((32701332880 : Int)+1) * 47913026398976895439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26658145498669629758 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P00AtanRatio) = N3.frac (32701332880) 1099511627776 := root129_rdn_cert (32701332880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32701332880 : Int) * 68719476736 = (2043833305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P00AtanRatio) = q11EdgeS000G036082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P00AtanUp_exact : rup q11EdgeS000G036082P00AtanRatio = q11EdgeS000G036082P00AtanUp := by
  have hBridge1 : q11EdgeS000G036082P00AtanRatio = N3.frac (1425014330000000000) (47913026398976895439) := rfl
  have hInt2 : 0 < (47913026398976895439 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32701332881 : Int)-1) * 47913026398976895439 < (1425014330000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21254880900307265679 rfl
  have hInt4 : (1425014330000000000 : Int) * 1099511627776 ≤ (32701332881 : Int) * 47913026398976895439 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26658145498669629759 rfl
  have hBridge5 : (rup q11EdgeS000G036082P00AtanRatio) = N3.frac (32701332881) 1099511627776 := root129_rup_cert (32701332881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P00AtanUp = N3.frac (32701332881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32701332881 : Int) * 1099511627776 = (32701332881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P00AtanRatio) = q11EdgeS000G036082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P00AtanH0 : Rat := ((1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593 : Rat) / (693 * 2 ^ 360))
def q11EdgeS000G036082P00AtanH1 : Rat := ((114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271 : Rat) / (693 * 2 ^ 288))
def q11EdgeS000G036082P00AtanH2 : Rat := ((72935337662855012725632521231963969726806208929969365910091614927573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G036082P00AtanH3 : Rat := ((2206255931390283746724422007850905807177169759 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G036082P00AtanH4 : Rat := ((51908436020358452343431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G036082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P00AtanP1 : Rat := ((4177254578627223025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G036082P00AtanP2 : Rat := ((17449455814662098589609925623090150625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G036082P00AtanP3 : Rat := ((72890819196350671317211605873516205324330425372718140625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G036082P00AtanP4 : Rat := ((304483508227844922764258607854239455649341845862921844731242055885187890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G036082P00AtanP5 : Rat := ((1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G036082P00AtanP6 : Rat := ((5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G036082P00AtanH6_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 6 0 = q11EdgeS000G036082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P00AtanH5_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 5 1 = q11EdgeS000G036082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4177254578627223025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH6)) = q11EdgeS000G036082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P00AtanDown ^ 2) 5 0 q11EdgeS000G036082P00AtanH6 q11EdgeS000G036082P00AtanH5 q11EdgeS000G036082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_789b262d5a97da18 : q11EdgeS000G036082P00AtanH4 = N3.frac (51908436020358452343431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanH4_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 4 2 = q11EdgeS000G036082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH4 = N3.frac (51908436020358452343431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_789b262d5a97da18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4177254578627223025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-4177254578627223025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH5) = N3.frac (-4177254578627223025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-4177254578627223025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51908436020358452343431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH5)) = N3.frac (51908436020358452343431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51908436020358452343431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51908436020358452343431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH5)) = q11EdgeS000G036082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P00AtanDown ^ 2) 4 1 q11EdgeS000G036082P00AtanH5 q11EdgeS000G036082P00AtanH4 q11EdgeS000G036082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ad40a6ac108de4e0 : q11EdgeS000G036082P00AtanH3 = N3.frac (2206255931390283746724422007850905807177169759) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanH3_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 3 3 = q11EdgeS000G036082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH3 = N3.frac (2206255931390283746724422007850905807177169759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ad40a6ac108de4e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P00AtanH4 = N3.frac (51908436020358452343431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_789b262d5a97da18
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4177254578627223025 : Int) * (51908436020358452343431 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-216834752035420612516300163040283130698775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH4) = N3.frac (-216834752035420612516300163040283130698775) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-216834752035420612516300163040283130698775 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2206255931390283746724422007850905807177169759 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH4)) = N3.frac (2206255931390283746724422007850905807177169759) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2206255931390283746724422007850905807177169759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2206255931390283746724422007850905807177169759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH4)) = q11EdgeS000G036082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P00AtanDown ^ 2) 3 2 q11EdgeS000G036082P00AtanH4 q11EdgeS000G036082P00AtanH3 q11EdgeS000G036082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d2de41a682d9ed0 : q11EdgeS000G036082P00AtanH2 = N3.frac (72935337662855012725632521231963969726806208929969365910091614927573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanH2_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 2 4 = q11EdgeS000G036082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH2 = N3.frac (72935337662855012725632521231963969726806208929969365910091614927573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0d2de41a682d9ed0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P00AtanH3 = N3.frac (2206255931390283746724422007850905807177169759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ad40a6ac108de4e0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4177254578627223025 : Int) * (2206255931390283746724422007850905807177169759 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-9216092691023531204934390563927974037618436522233637829178500975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH3) = N3.frac (-9216092691023531204934390563927974037618436522233637829178500975) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-9216092691023531204934390563927974037618436522233637829178500975 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72935337662855012725632521231963969726806208929969365910091614927573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH3)) = N3.frac (72935337662855012725632521231963969726806208929969365910091614927573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72935337662855012725632521231963969726806208929969365910091614927573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72935337662855012725632521231963969726806208929969365910091614927573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH3)) = q11EdgeS000G036082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P00AtanDown ^ 2) 2 3 q11EdgeS000G036082P00AtanH3 q11EdgeS000G036082P00AtanH2 q11EdgeS000G036082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e45a1c97b55167d5 : q11EdgeS000G036082P00AtanH1 = N3.frac (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanH1_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 1 5 = q11EdgeS000G036082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH1 = N3.frac (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e45a1c97b55167d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P00AtanH2 = N3.frac (72935337662855012725632521231963969726806208929969365910091614927573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0d2de41a682d9ed0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4177254578627223025 : Int) * (72935337662855012725632521231963969726806208929969365910091614927573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-60933894639176729115337811696017683495568762670918965820304946739815398684240298593665 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH2) = N3.frac (-60933894639176729115337811696017683495568762670918965820304946739815398684240298593665) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-60933894639176729115337811696017683495568762670918965820304946739815398684240298593665 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH2)) = N3.frac (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH2)) = q11EdgeS000G036082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P00AtanDown ^ 2) 1 4 q11EdgeS000G036082P00AtanH2 q11EdgeS000G036082P00AtanH1 q11EdgeS000G036082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcac2600f4f615c2 : q11EdgeS000G036082P00AtanH0 = N3.frac (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanH0_exact : hsum (-q11EdgeS000G036082P00AtanDown ^ 2) 0 6 = q11EdgeS000G036082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge8 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (-4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P00AtanH0 = N3.frac (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fcac2600f4f615c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P00AtanH1 = N3.frac (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e45a1c97b55167d5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4177254578627223025 : Int) * (114820733716021537608777961510219596379709802071516403762926873715580028411210969449542271 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-479635435636588127856949432488201582334228500670276411698230495012938920191780183706584279710591126081989775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH1) = N3.frac (-479635435636588127856949432488201582334228500670276411698230495012938920191780183706584279710591126081989775) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-479635435636588127856949432488201582334228500670276411698230495012938920191780183706584279710591126081989775 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH1)) = N3.frac (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P00AtanDown ^ 2)) * q11EdgeS000G036082P00AtanH1)) = q11EdgeS000G036082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P00AtanDown ^ 2) 0 5 q11EdgeS000G036082P00AtanH1 q11EdgeS000G036082P00AtanH0 q11EdgeS000G036082P00AtanH1_exact hBridge33
theorem q11EdgeS000G036082P00AtanP0_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f53f1c925fb8f4e8 : q11EdgeS000G036082P00AtanP1 = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanP1_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP1 = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f53f1c925fb8f4e8
  have hBridge2 : q11EdgeS000G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge10 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4177254578627223025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00AtanP0 * (q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4177254578627223025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (4177254578627223025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P00AtanP0 * (q11EdgeS000G036082P00AtanDown ^ 2)) = q11EdgeS000G036082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00AtanDown ^ 2) 0 q11EdgeS000G036082P00AtanP0 q11EdgeS000G036082P00AtanP1 q11EdgeS000G036082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a0f82633c41325fb : q11EdgeS000G036082P00AtanP2 = N3.frac (17449455814662098589609925623090150625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanP2_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP2 = N3.frac (17449455814662098589609925623090150625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a0f82633c41325fb
  have hBridge2 : q11EdgeS000G036082P00AtanP1 = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f53f1c925fb8f4e8
  have hBridge3 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge10 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4177254578627223025 : Int) * (4177254578627223025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (17449455814662098589609925623090150625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00AtanP1 * (q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (17449455814662098589609925623090150625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17449455814662098589609925623090150625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (17449455814662098589609925623090150625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P00AtanP1 * (q11EdgeS000G036082P00AtanDown ^ 2)) = q11EdgeS000G036082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00AtanDown ^ 2) 1 q11EdgeS000G036082P00AtanP1 q11EdgeS000G036082P00AtanP2 q11EdgeS000G036082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8023dcd9ff068387 : q11EdgeS000G036082P00AtanP3 = N3.frac (72890819196350671317211605873516205324330425372718140625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanP3_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP3 = N3.frac (72890819196350671317211605873516205324330425372718140625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8023dcd9ff068387
  have hBridge2 : q11EdgeS000G036082P00AtanP2 = N3.frac (17449455814662098589609925623090150625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a0f82633c41325fb
  have hBridge3 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge10 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17449455814662098589609925623090150625 : Int) * (4177254578627223025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (72890819196350671317211605873516205324330425372718140625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00AtanP2 * (q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (72890819196350671317211605873516205324330425372718140625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72890819196350671317211605873516205324330425372718140625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (72890819196350671317211605873516205324330425372718140625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P00AtanP2 * (q11EdgeS000G036082P00AtanDown ^ 2)) = q11EdgeS000G036082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00AtanDown ^ 2) 2 q11EdgeS000G036082P00AtanP2 q11EdgeS000G036082P00AtanP3 q11EdgeS000G036082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf3927b55fd81c5f : q11EdgeS000G036082P00AtanP4 = N3.frac (304483508227844922764258607854239455649341845862921844731242055885187890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanP4_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP4 = N3.frac (304483508227844922764258607854239455649341845862921844731242055885187890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_bf3927b55fd81c5f
  have hBridge2 : q11EdgeS000G036082P00AtanP3 = N3.frac (72890819196350671317211605873516205324330425372718140625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8023dcd9ff068387
  have hBridge3 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge10 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72890819196350671317211605873516205324330425372718140625 : Int) * (4177254578627223025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (304483508227844922764258607854239455649341845862921844731242055885187890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00AtanP3 * (q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (304483508227844922764258607854239455649341845862921844731242055885187890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304483508227844922764258607854239455649341845862921844731242055885187890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (304483508227844922764258607854239455649341845862921844731242055885187890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P00AtanP3 * (q11EdgeS000G036082P00AtanDown ^ 2)) = q11EdgeS000G036082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00AtanDown ^ 2) 3 q11EdgeS000G036082P00AtanP3 q11EdgeS000G036082P00AtanP4 q11EdgeS000G036082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d3e083c709768d6 : q11EdgeS000G036082P00AtanP5 = N3.frac (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanP5_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP5 = N3.frac (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9d3e083c709768d6
  have hBridge2 : q11EdgeS000G036082P00AtanP4 = N3.frac (304483508227844922764258607854239455649341845862921844731242055885187890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_bf3927b55fd81c5f
  have hBridge3 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge10 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304483508227844922764258607854239455649341845862921844731242055885187890625 : Int) * (4177254578627223025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00AtanP4 * (q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P00AtanP4 * (q11EdgeS000G036082P00AtanDown ^ 2)) = q11EdgeS000G036082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00AtanDown ^ 2) 4 q11EdgeS000G036082P00AtanP4 q11EdgeS000G036082P00AtanP5 q11EdgeS000G036082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e7fc32a64200544 : q11EdgeS000G036082P00AtanP6 = N3.frac (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanP6_exact : (q11EdgeS000G036082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P00AtanP6 = N3.frac (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_1e7fc32a64200544
  have hBridge2 : q11EdgeS000G036082P00AtanP5 = N3.frac (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9d3e083c709768d6
  have hBridge3 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2043833305 : Int) * (2043833305 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (4177254578627223025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P00AtanDown ^ 2) = (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanDown) := pow_two q11EdgeS000G036082P00AtanDown
  have hBridge10 : (q11EdgeS000G036082P00AtanDown ^ 2) = N3.frac (4177254578627223025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1271905128861244937784336966122118168720066018764594168181011632363442912802971132701181640625 : Int) * (4177254578627223025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P00AtanP5 * (q11EdgeS000G036082P00AtanDown ^ 2)) = N3.frac (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P00AtanP5 * (q11EdgeS000G036082P00AtanDown ^ 2)) = q11EdgeS000G036082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P00AtanDown ^ 2) 5 q11EdgeS000G036082P00AtanP5 q11EdgeS000G036082P00AtanP6 q11EdgeS000G036082P00AtanP5_exact hBridge19
def q11EdgeS000G036082P00AtanSeries : QI := ⟨((204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Rat) / (9009 * 2 ^ 468)), ((204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G036082P00AtanShifted : QI := ⟨((204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Rat) / (9009 * 2 ^ 468)), ((204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G036082P00AtanPositive : QI := ⟨((1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267 : Rat) / (859165191650390625 * 2 ^ 468)), ((1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G036082P00AtanValue : QI := ⟨((13237633831 : Rat) / 8589934592), ((847208565185 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ac30077e2426b13f : q11EdgeS000G036082P00AtanSeries.lo = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4642b424f3edb5ad : q11EdgeS000G036082P00AtanSeries.hi = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanSeries_exact : atser q11EdgeS000G036082P00AtanRatio = q11EdgeS000G036082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P00AtanRatio q11EdgeS000G036082P00AtanDown q11EdgeS000G036082P00AtanUp q11EdgeS000G036082P00AtanH0 q11EdgeS000G036082P00AtanP6 q11EdgeS000G036082P00AtanSeries
    q11EdgeS000G036082P00AtanDown_exact q11EdgeS000G036082P00AtanUp_exact q11EdgeS000G036082P00AtanH0_exact q11EdgeS000G036082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00AtanDown = N3.frac (2043833305) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G036082P00AtanUp = N3.frac (32701332881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082P00AtanH0 = N3.frac (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fcac2600f4f615c2
  have hBridge7 : q11EdgeS000G036082P00AtanP6 = N3.frac (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_1e7fc32a64200544
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2043833305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043833305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2043833305 : Int) * (1627060374426629838799553104142522358389013777892795393988454412776807915484231871136636821600934120075048948593 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (3325440182498916343445307853362620662782612505361167945784199914307457549254298300571526541677332573720254140639606289865 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanH0) = N3.frac (3325440182498916343445307853362620662782612505361167945784199914307457549254298300571526541677332573720254140639606289865) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2043833305 : Int) * (5313071523115083525576311623571277656853309654538695079835468291025297730959052539260947297150843600957275390625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) = N3.frac (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) / (13 : Rat)) = N3.frac (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((3325440182498916343445307853362620662782612505361167945784199914307457549254298300571526541677332573720254140639606289865 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanH0) - ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) / (13 : Rat))) = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((3325440182498916343445307853362620662782612505361167945784199914307457549254298300571526541677332573720254140639606289865 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (10859032530789685057429685015313600316479155771424229415407364013468936100075041170986344171766625760482609325416259765625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (204151314362070382844283857689611374071005378255897660250227013366594914435067833826445106692839064697945681661229508972346998477525865389461645 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanH0) + ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) / (13 : Rat))) = N3.frac (204151314362070382844283857689611374071005378255897660250227013366594914435067833826445106692839064697945681661229508972346998477525865389461645) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32701332881 : Int) * 68719476736 - (2043833305 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G036082P00AtanUp - q11EdgeS000G036082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((204151314362070382844283857689611374071005378255897660250227013366594914435067833826445106692839064697945681661229508972346998477525865389461645 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanH0) + ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P00AtanUp - q11EdgeS000G036082P00AtanDown)) = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P00AtanSeries.lo = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ac30077e2426b13f
  have hBridge52 : q11EdgeS000G036082P00AtanSeries.hi = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4642b424f3edb5ad
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanH0) - ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) / (13 : Rat))) = q11EdgeS000G036082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanH0) + ((q11EdgeS000G036082P00AtanDown * q11EdgeS000G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P00AtanUp - q11EdgeS000G036082P00AtanDown)) = q11EdgeS000G036082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a983da09d4e15530 : q11EdgeS000G036082P00AtanShifted.lo = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a53419808d168a57 : q11EdgeS000G036082P00AtanShifted.hi = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanShifted_exact : atanS q11EdgeS000G036082P00AtanReduced = q11EdgeS000G036082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P00AtanReduced q11EdgeS000G036082P00AtanRatio q11EdgeS000G036082P00AtanIndex q11EdgeS000G036082P00AtanSeries q11EdgeS000G036082P00AtanShifted
    q11EdgeS000G036082P00AtanIndex_exact q11EdgeS000G036082P00AtanRatio_exact q11EdgeS000G036082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00AtanSeries.lo = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ac30077e2426b13f
  have hBridge5 : q11EdgeS000G036082P00AtanSeries.hi = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4642b424f3edb5ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P00AtanSeries.lo) = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P00AtanSeries.hi) = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P00AtanShifted.lo = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a983da09d4e15530
  have hBridge17 : q11EdgeS000G036082P00AtanShifted.hi = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a53419808d168a57
  have hInt18 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P00AtanSeries.lo) = q11EdgeS000G036082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P00AtanSeries.hi) = q11EdgeS000G036082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ea5ddc57e7825603 : q11EdgeS000G036082P00AtanPositive.lo = N3.frac (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e86af8dc86fd0813 : q11EdgeS000G036082P00AtanPositive.hi = N3.frac (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P00AtanPositive_exact : atanP q11EdgeS000G036082P00AtanMagnitude = q11EdgeS000G036082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P00AtanMagnitude q11EdgeS000G036082P00AtanReduced q11EdgeS000G036082P00AtanShifted q11EdgeS000G036082P00AtanPositive
    q11EdgeS000G036082P00AtanReduced_exact q11EdgeS000G036082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00AtanMagnitude = N3.frac (47913026398976895439) (1425014330000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1425014330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425014329999999999 rfl
  have hInt7 : (1 : Int) * 1425014330000000000 < (47913026398976895439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46488012068976895438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P00AtanShifted.lo = N3.frac (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a983da09d4e15530
  have hBridge24 : q11EdgeS000G036082P00AtanShifted.hi = N3.frac (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a53419808d168a57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (204151314368315128162867462957096857417241638526962375653242196248022627070507114666950327002330847054093730025999358327234819672177672436420749 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267 : Int) * 100000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P00AtanShifted.hi) = N3.frac (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (204151314362070382829233238601936870581407834824673010211586903467400932465313227303777161258135057634958608639160965668318101952498929354305395 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469 : Int) * 200000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P00AtanShifted.lo) = N3.frac (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P00AtanPositive.lo = N3.frac (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea5ddc57e7825603
  have hBridge46 : q11EdgeS000G036082P00AtanPositive.hi = N3.frac (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e86af8dc86fd0813
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P00AtanShifted.hi) = q11EdgeS000G036082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P00AtanShifted.lo) = q11EdgeS000G036082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P00AtanValue_exact : atanI q11EdgeS000G036082P00AtanArgument = q11EdgeS000G036082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P00AtanArgument q11EdgeS000G036082P00AtanMagnitude q11EdgeS000G036082P00AtanPositive q11EdgeS000G036082P00AtanValue
    q11EdgeS000G036082P00AtanMagnitude_exact q11EdgeS000G036082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00AtanArgument = N3.frac (47913026398976895439) (1425014330000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1425014330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425014329999999999 rfl
  have hInt7 : (0 : Int) * 1425014330000000000 ≤ (47913026398976895439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47913026398976895439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P00AtanPositive.lo = N3.frac (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ea5ddc57e7825603
  have hBridge10 : q11EdgeS000G036082P00AtanPositive.hi = N3.frac (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e86af8dc86fd0813
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694417130368 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 299106471081998911594456697854801359988240924781530664684578364740665046294310275040213812395065892502156824918946564216107316246721742533707819506099596296192 rfl
  have hInt13 : (1009102195987347305413991914518846969798181184871068618538690282095799127147407924489360426997658537453618058124313565994967225909806433006252297251013176555267 : Int) * 1099511627776 < ((1694417130368 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 355702535635913336101429120671501925010954577061674175823016155701172888367049914084351705192963703711534130796138635484214006360497201056692180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P00AtanPositive.lo) = N3.frac (1694417130368) 1099511627776 := root129_rdn_cert (1694417130368 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694417130370 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 299106476260021291936181788567776338812672100479847297860698061087944241511533301617723067775910423980883204802383729755284054251853366584230464283618725330943 rfl
  have hInt17 : (1009102195987942850740984433402225195552712269132451791061256230001116310884895570492751139588159303302036212077423085834529172597378321166973462007664993929469 : Int) * 1099511627776 ≤ (1694417130370 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 355702530457890955759704029958526946186523401363357542646896459353893693149826887506842449812119172232807750912701469945037268355365577006169535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G036082P00AtanPositive.hi) = N3.frac (1694417130370) 1099511627776 := root129_rup_cert (1694417130370 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P00AtanValue.lo = N3.frac (13237633831) (8589934592) := rfl
  have hBridge20 : q11EdgeS000G036082P00AtanValue.hi = N3.frac (847208565185) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694417130368 : Int) * 8589934592 = (13237633831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P00AtanPositive.lo) = q11EdgeS000G036082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694417130370 : Int) * 549755813888 = (847208565185 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P00AtanPositive.hi) = q11EdgeS000G036082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P00 : EV := ⟨⟨((-220549561259 : Rat) / 549755813888), ((-441099122515 : Rat) / 1099511627776)⟩, ⟨((844373127597 : Rat) / 1099511627776), ((422186563799 : Rat) / 549755813888)⟩, ⟨((13237633831 : Rat) / 8589934592), ((847208565185 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G036082P00AtU_exact : edge q11EdgeS000G036082P00U q11EdgeS000G036082Y = q11EdgeS000G036082P00 := by
  refine q11Edge082_exact q11EdgeS000G036082P00U q11EdgeS000G036082Y q11EdgeS000G036082P00LogArgument q11EdgeS000G036082P00AtanArgument q11EdgeS000G036082P00LogValue q11EdgeS000G036082P00AtanValue q11EdgeS000G036082P00
    q11EdgeS000G036082P00LogArgument_exact q11EdgeS000G036082P00AtanArgument_exact q11EdgeS000G036082P00LogValue_exact q11EdgeS000G036082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P00U = N3.frac (431217237590792058951) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (431217237590792058951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431217237590792058951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P00LogValue.lo = N3.frac (844373127597) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G036082P00LogValue.hi = N3.frac (422186563799) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844373127597 : Int) * (1099511627776 : Int) = (844373127597 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) = N3.frac (844373127597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422186563799 : Int) * (549755813888 : Int) = (422186563799 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) = N3.frac (422186563799) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P00AtanValue.lo = N3.frac (13237633831) (8589934592) := rfl
  have hBridge37 : q11EdgeS000G036082P00AtanValue.hi = N3.frac (847208565185) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844373127597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255138500179 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255138500179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431217237590792058951 : Int) * (-255138500179 : Int) * (220074759335088472447904645120000 : Int) = (-110020119250246185261421492052229 : Int) * 200156827609215245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) - (1 : Rat))) = N3.frac (-110020119250246185261421492052229) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2686459464539654204686336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (13237633831 : Int) * (2686459464539654204686336 : Int) = (265272439281578412609375 : Int) * 40031365521843049 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.lo) = N3.frac (265272439281578412609375) (2686459464539654204686336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2686459464539654204686336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220074759335088472447904645120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-110020119250246185261421492052229 : Int) * 2686459464539654204686336 + (265272439281578412609375 : Int) * 220074759335088472447904645120000) * (220074759335088472447904645120000 : Int) = (-88289001024299281700461492052229 : Int) * 220074759335088472447904645120000 * 2686459464539654204686336 := rfl
  have hBridge57 : ((q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.lo)) = N3.frac (-88289001024299281700461492052229) (220074759335088472447904645120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422186563799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127569250089 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127569250089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431217237590792058951 : Int) * (-127569250089 : Int) * (110037379667544236223952322560000 : Int) = (-55010059624907484011915349996639 : Int) * 200156827609215245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) - (1 : Rat))) = N3.frac (-55010059624907484011915349996639) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (847208565185 : Int) * (171933405730537869099925504 : Int) = (16977436114041057671015625 : Int) * 40031365521843049 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.hi) = N3.frac (16977436114041057671015625) (171933405730537869099925504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171933405730537869099925504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110037379667544236223952322560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-55010059624907484011915349996639 : Int) * 171933405730537869099925504 + (16977436114041057671015625 : Int) * 110037379667544236223952322560000) * (110037379667544236223952322560000 : Int) = (-44144500511921207102465349996639 : Int) * 110037379667544236223952322560000 * 171933405730537869099925504 := rfl
  have hBridge77 : ((q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.hi)) = N3.frac (-44144500511921207102465349996639) (110037379667544236223952322560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220074759335088472447904645120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-441099122518 : Int) * 220074759335088472447904645120000 ≤ (-88289001024299281700461492052229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123319772405774053416196213047296 rfl
  have hInt80 : (-88289001024299281700461492052229 : Int) * 1099511627776 < ((-441099122518 : Int)+1) * 220074759335088472447904645120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96754986929314419031708432072703 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.lo))) = N3.frac (-441099122518) 1099511627776 := root129_rdn_cert (-441099122518 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110037379667544236223952322560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-441099122515 : Int)-1) * 110037379667544236223952322560000 < (-44144500511921207102465349996639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92750688712301345194087741915135 rfl
  have hInt84 : (-44144500511921207102465349996639 : Int) * 1099511627776 ≤ (-441099122515 : Int) * 110037379667544236223952322560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17286690955242891029864580644864 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.hi))) = N3.frac (-441099122515) 1099511627776 := root129_rup_cert (-441099122515 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P00.g.lo = N3.frac (-220549561259) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-441099122518 : Int) * 549755813888 = (-220549561259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.lo))) = q11EdgeS000G036082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P00.g.hi = N3.frac (-441099122515) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-441099122515 : Int) * 1099511627776 = (-441099122515 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P00AtanValue.hi))) = q11EdgeS000G036082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P00.l.lo = N3.frac (844373127597) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844373127597 : Int) * 1099511627776 = (844373127597 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.lo) = q11EdgeS000G036082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P00.l.hi = N3.frac (422186563799) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422186563799 : Int) * 549755813888 = (422186563799 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P00LogValue.hi) = q11EdgeS000G036082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P00.a.lo = N3.frac (13237633831) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13237633831 : Int) * 8589934592 = (13237633831 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS000G036082P00AtanValue.lo = q11EdgeS000G036082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P00.a.hi = N3.frac (847208565185) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (847208565185 : Int) * 549755813888 = (847208565185 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G036082P00AtanValue.hi = q11EdgeS000G036082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P00_exact : edge (q11EdgeS000G036082X - pinnedEdge 0) q11EdgeS000G036082Y = q11EdgeS000G036082P00 := by
  rw [q11EdgeS000G036082P00U_exact]
  exact q11EdgeS000G036082P00AtU_exact

end Li2Lean.P0.Q11Data
end
