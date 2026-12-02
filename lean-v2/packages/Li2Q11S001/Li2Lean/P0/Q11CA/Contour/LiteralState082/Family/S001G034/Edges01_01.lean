/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G034.Coordinates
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
def q11EdgeS001G034082P01U : Rat := ((202968144607389989527 : Rat) / 100327218950133302500)
def q11EdgeS001G034082P01LogArgument : Rat := ((41367664615005779249896855153609169683729 : Rat) / 10065550862267986840708182519556506250000)
def q11EdgeS001G034082P01AtanArgument : Rat := ((28995449229627141361 : Rat) / 1871357085000000000)
theorem q11EdgeS001G034082P01U_exact : q11EdgeS001G034082X - pinnedEdge 1 = q11EdgeS001G034082P01U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (12 : Int) * 200654437900266605000) * (100327218950133302500 : Int) = (202968144607389989527 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 1) = N3.frac (202968144607389989527) (100327218950133302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P01U = N3.frac (202968144607389989527) (100327218950133302500) := rfl
  have hInt9 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202968144607389989527 : Int) * 100327218950133302500 = (202968144607389989527 : Int) * 100327218950133302500 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 1) = q11EdgeS001G034082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P01LogArgument_exact : q11EdgeS001G034082P01U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P01LogArgument := by
  have hBridge1 : q11EdgeS001G034082P01U = N3.frac (202968144607389989527) (100327218950133302500) := rfl
  have hInt2 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202968144607389989527 : Int) * (202968144607389989527 : Int) * (10065550862267986840708182519556506250000 : Int) = (41196067725366374085871855153609169683729 : Int) * 100327218950133302500 * 100327218950133302500 := rfl
  have hBridge6 : (q11EdgeS001G034082P01U * q11EdgeS001G034082P01U) = N3.frac (41196067725366374085871855153609169683729) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01U ^ 2) = (q11EdgeS001G034082P01U * q11EdgeS001G034082P01U) := pow_two q11EdgeS001G034082P01U
  have hBridge8 : (q11EdgeS001G034082P01U ^ 2) = N3.frac (41196067725366374085871855153609169683729) (10065550862267986840708182519556506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((41196067725366374085871855153609169683729 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 10065550862267986840708182519556506250000) * (10065550862267986840708182519556506250000 : Int) = (41367664615005779249896855153609169683729 : Int) * 10065550862267986840708182519556506250000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P01U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (41367664615005779249896855153609169683729) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P01LogArgument = N3.frac (41367664615005779249896855153609169683729) (10065550862267986840708182519556506250000) := rfl
  have hInt23 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41367664615005779249896855153609169683729 : Int) * 10065550862267986840708182519556506250000 = (41367664615005779249896855153609169683729 : Int) * 10065550862267986840708182519556506250000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P01U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P01AtanArgument_exact : q11EdgeS001G034082P01U / q11EdgeS001G034082Y = q11EdgeS001G034082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P01U = N3.frac (202968144607389989527) (100327218950133302500) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871357085000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202968144607389989527 : Int) * 40130887580053321 * (1871357085000000000 : Int) = (28995449229627141361 : Int) * 100327218950133302500 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P01U / q11EdgeS001G034082Y) = N3.frac (28995449229627141361) (1871357085000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P01AtanArgument = N3.frac (28995449229627141361) (1871357085000000000) := rfl
  have hInt10 : (1871357085000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1871357085000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28995449229627141361 : Int) * 1871357085000000000 = (28995449229627141361 : Int) * 1871357085000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P01U / q11EdgeS001G034082Y) = q11EdgeS001G034082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P01LogK : Int := 2
def q11EdgeS001G034082P01LogDown : Rat := ((1129700422771 : Rat) / 1099511627776)
def q11EdgeS001G034082P01LogUp : Rat := ((282425105693 : Rat) / 274877906944)
def q11EdgeS001G034082P01LogY : Rat := ((30188794995 : Rat) / 2229212050547)
theorem q11EdgeS001G034082P01LogK_exact : logRed q11EdgeS001G034082P01LogArgument = q11EdgeS001G034082P01LogK := by
  have hBridge1 : q11EdgeS001G034082P01LogArgument = N3.frac (41367664615005779249896855153609169683729) (10065550862267986840708182519556506250000) := rfl
  have hInt2 : (10065550862267986840708182519556506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3593227998437901593108617093678677223631 : Int) * 41367664615005779249896855153609169683729 + (14767542557639516112912109112964307093452 : Int) * 10065550862267986840708182519556506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P01LogArgument.num = (41367664615005779249896855153609169683729 : Int) ∧ q11EdgeS001G034082P01LogArgument.den = (10065550862267986840708182519556506250000 : Nat) := N3.canonical hInt2 (-3593227998437901593108617093678677223631) (14767542557639516112912109112964307093452) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41367664615005779249896855153609169683729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41367664615005779249896855153609169683729 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41367664615005779249896855153609169683729 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10065550862267986840708182519556506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10065550862267986840708182519556506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10065550862267986840708182519556506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41367664615005779249896855153609169683729 : Int) * 1 * (40262203449071947362832730078226025000000 : Int) = (41367664615005779249896855153609169683729 : Int) * 10065550862267986840708182519556506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P01LogArgument / pow2z (2 : Int)) = N3.frac (41367664615005779249896855153609169683729) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41367664615005779249896855153609169683729 : Int) * 3 ≤ (4 : Int) * 40262203449071947362832730078226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36945819951270451701640354852076590948813 rfl
  have hBridge42 : (q11EdgeS001G034082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt45 : (2 : Int) * 40262203449071947362832730078226025000000 ≤ (41367664615005779249896855153609169683729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43578586946873443024025105304375459051187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41367664615005779249896855153609169683729 : Int) - (Nat.log2 10065550862267986840708182519556506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G034082P01LogDown_exact : rdn (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK) = q11EdgeS001G034082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogArgument = N3.frac (41367664615005779249896855153609169683729) (10065550862267986840708182519556506250000) := rfl
  have hInt10 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41367664615005779249896855153609169683729 : Int) * 1 * (40262203449071947362832730078226025000000 : Int) = (41367664615005779249896855153609169683729 : Int) * 10065550862267986840708182519556506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK) = N3.frac (41367664615005779249896855153609169683729) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40262203449071947362832730078226025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129700422771 : Int) * 40262203449071947362832730078226025000000 ≤ (41367664615005779249896855153609169683729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28047395313021788520044336081848616656704 rfl
  have hInt18 : (41367664615005779249896855153609169683729 : Int) * 1099511627776 < ((1129700422771 : Int)+1) * 40262203449071947362832730078226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12214808136050158842788393996377408343295 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK)) = N3.frac (1129700422771) 1099511627776 := root129_rdn_cert (1129700422771 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P01LogDown = N3.frac (1129700422771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129700422771 : Int) * 1099511627776 = (1129700422771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK)) = q11EdgeS001G034082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P01LogUp_exact : rup (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK) = q11EdgeS001G034082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogArgument = N3.frac (41367664615005779249896855153609169683729) (10065550862267986840708182519556506250000) := rfl
  have hInt10 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41367664615005779249896855153609169683729 : Int) * 1 * (40262203449071947362832730078226025000000 : Int) = (41367664615005779249896855153609169683729 : Int) * 10065550862267986840708182519556506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK) = N3.frac (41367664615005779249896855153609169683729) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40262203449071947362832730078226025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129700422772 : Int)-1) * 40262203449071947362832730078226025000000 < (41367664615005779249896855153609169683729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28047395313021788520044336081848616656703 rfl
  have hInt18 : (41367664615005779249896855153609169683729 : Int) * 1099511627776 ≤ (1129700422772 : Int) * 40262203449071947362832730078226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12214808136050158842788393996377408343296 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK)) = N3.frac (1129700422772) 1099511627776 := root129_rup_cert (1129700422772 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P01LogUp = N3.frac (282425105693) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129700422772 : Int) * 274877906944 = (282425105693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P01LogArgument / pow2z q11EdgeS001G034082P01LogK)) = q11EdgeS001G034082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P01LogY_exact : logCoordinate q11EdgeS001G034082P01LogDown = q11EdgeS001G034082P01LogY := by
  have hBridge1 : q11EdgeS001G034082P01LogDown = N3.frac (1129700422771) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129700422771 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (30188794995 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P01LogDown - (1 : Rat)) = N3.frac (30188794995) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129700422771 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2229212050547 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P01LogDown + (1 : Rat)) = N3.frac (2229212050547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30188794995 : Int) * 1099511627776 * (2229212050547 : Int) = (30188794995 : Int) * 1099511627776 * (2229212050547 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P01LogDown - (1 : Rat)) / (q11EdgeS001G034082P01LogDown + (1 : Rat))) = N3.frac (30188794995) (2229212050547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P01LogDown = ((q11EdgeS001G034082P01LogDown - (1 : Rat)) / (q11EdgeS001G034082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P01LogDown = N3.frac (30188794995) (2229212050547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt23 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30188794995 : Int) * 2229212050547 = (30188794995 : Int) * 2229212050547 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P01LogDown = q11EdgeS001G034082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P01LogH0 : Rat := ((233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748 : Rat) / 233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773)
def q11EdgeS001G034082P01LogH1 : Rat := ((46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717 : Rat) / 140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791)
def q11EdgeS001G034082P01LogH2 : Rat := ((9450524519015954001770073323946227320477038588039138137126030545273034746208 : Rat) / 47246432579648978268760788730840434520105674668122952966857888458140523236665)
def q11EdgeS001G034082P01LogH3 : Rat := ((271681562645110665765372283251762639143405027178791 : Rat) / 1901499666035791368942046957073545732610723886177437)
def q11EdgeS001G034082P01LogH4 : Rat := ((54671452299432816546441524 : Rat) / 491969250264092087816921691)
def q11EdgeS001G034082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P01LogP1 : Rat := ((911363343250137050025 : Rat) / 4969386366303960482999209)
def q11EdgeS001G034082P01LogP2 : Rat := ((830583143420067125300453010945209352500625 : Rat) / 24694800857607680116130479961994100423515894625681)
def q11EdgeS001G034082P01LogP3 : Rat := ((756963030434520445893807815579578943283798713929921694468765625 : Rat) / 122718006700386956542235814885299829922352401735384293420410099891274086329)
def q11EdgeS001G034082P01LogP4 : Rat := ((689868358133559795582506552067557259686895306170890299877598336317150767940625390625 : Rat) / 609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761)
def q11EdgeS001G034082P01LogP5 : Rat := ((628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625 : Rat) / 3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049)
def q11EdgeS001G034082P01LogP6 : Rat := ((572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625 : Rat) / 15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241)
theorem q11EdgeS001G034082P01LogH6_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 6 0 = q11EdgeS001G034082P01LogH6 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P01LogH5_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 5 1 = q11EdgeS001G034082P01LogH5 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (911363343250137050025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4969386366303960482999209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH6)) = q11EdgeS001G034082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 5 0 q11EdgeS001G034082P01LogH6 q11EdgeS001G034082P01LogH5 q11EdgeS001G034082P01LogH6_exact hBridge32
theorem q11EdgeS001G034082P01LogH4_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 4 2 = q11EdgeS001G034082P01LogH4 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH4 = N3.frac (54671452299432816546441524) (491969250264092087816921691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54663250029343565312991299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (911363343250137050025 : Int) * (1 : Int) * (54663250029343565312991299 : Int) = (911363343250137050025 : Int) * 4969386366303960482999209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH5) = N3.frac (911363343250137050025) (54663250029343565312991299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54663250029343565312991299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491969250264092087816921691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54663250029343565312991299 + (911363343250137050025 : Int) * 9) * (491969250264092087816921691 : Int) = (54671452299432816546441524 : Int) * 9 * 54663250029343565312991299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH5)) = N3.frac (54671452299432816546441524) (491969250264092087816921691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491969250264092087816921691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491969250264092087816921691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54671452299432816546441524 : Int) * 491969250264092087816921691 = (54671452299432816546441524 : Int) * 491969250264092087816921691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH5)) = q11EdgeS001G034082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 4 1 q11EdgeS001G034082P01LogH5 q11EdgeS001G034082P01LogH4 q11EdgeS001G034082P01LogH5_exact hBridge32
theorem q11EdgeS001G034082P01LogH3_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 3 3 = q11EdgeS001G034082P01LogH3 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH3 = N3.frac (271681562645110665765372283251762639143405027178791) (1901499666035791368942046957073545732610723886177437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P01LogH4 = N3.frac (54671452299432816546441524) (491969250264092087816921691) := rfl
  have hInt19 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491969250264092087816921691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271642809433684481277435279581935104658674840882491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (911363343250137050025 : Int) * (54671452299432816546441524 : Int) * (271642809433684481277435279581935104658674840882491 : Int) = (5536173060883498276714809975362069247169470900 : Int) * 4969386366303960482999209 * 491969250264092087816921691 := rfl
  have hBridge23 : ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH4) = N3.frac (5536173060883498276714809975362069247169470900) (271642809433684481277435279581935104658674840882491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271642809433684481277435279581935104658674840882491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1901499666035791368942046957073545732610723886177437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271642809433684481277435279581935104658674840882491 + (5536173060883498276714809975362069247169470900 : Int) * 7) * (1901499666035791368942046957073545732610723886177437 : Int) = (271681562645110665765372283251762639143405027178791 : Int) * 7 * 271642809433684481277435279581935104658674840882491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH4)) = N3.frac (271681562645110665765372283251762639143405027178791) (1901499666035791368942046957073545732610723886177437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1901499666035791368942046957073545732610723886177437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1901499666035791368942046957073545732610723886177437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271681562645110665765372283251762639143405027178791 : Int) * 1901499666035791368942046957073545732610723886177437 = (271681562645110665765372283251762639143405027178791 : Int) * 1901499666035791368942046957073545732610723886177437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH4)) = q11EdgeS001G034082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 3 2 q11EdgeS001G034082P01LogH4 q11EdgeS001G034082P01LogH3 q11EdgeS001G034082P01LogH4_exact hBridge32
theorem q11EdgeS001G034082P01LogH2_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 2 4 = q11EdgeS001G034082P01LogH2 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH2 = N3.frac (9450524519015954001770073323946227320477038588039138137126030545273034746208) (47246432579648978268760788730840434520105674668122952966857888458140523236665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P01LogH3 = N3.frac (271681562645110665765372283251762639143405027178791) (1901499666035791368942046957073545732610723886177437) := rfl
  have hInt19 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1901499666035791368942046957073545732610723886177437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9449286515929795653752157746168086904021134933624590593371577691628104647333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (911363343250137050025 : Int) * (271681562645110665765372283251762639143405027178791 : Int) * (9449286515929795653752157746168086904021134933624590593371577691628104647333 : Int) = (247600617231669603583115555628083291180730882909508750890570728986019775 : Int) * 4969386366303960482999209 * 1901499666035791368942046957073545732610723886177437 := rfl
  have hBridge23 : ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH3) = N3.frac (247600617231669603583115555628083291180730882909508750890570728986019775) (9449286515929795653752157746168086904021134933624590593371577691628104647333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9449286515929795653752157746168086904021134933624590593371577691628104647333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47246432579648978268760788730840434520105674668122952966857888458140523236665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9449286515929795653752157746168086904021134933624590593371577691628104647333 + (247600617231669603583115555628083291180730882909508750890570728986019775 : Int) * 5) * (47246432579648978268760788730840434520105674668122952966857888458140523236665 : Int) = (9450524519015954001770073323946227320477038588039138137126030545273034746208 : Int) * 5 * 9449286515929795653752157746168086904021134933624590593371577691628104647333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH3)) = N3.frac (9450524519015954001770073323946227320477038588039138137126030545273034746208) (47246432579648978268760788730840434520105674668122952966857888458140523236665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47246432579648978268760788730840434520105674668122952966857888458140523236665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47246432579648978268760788730840434520105674668122952966857888458140523236665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9450524519015954001770073323946227320477038588039138137126030545273034746208 : Int) * 47246432579648978268760788730840434520105674668122952966857888458140523236665 = (9450524519015954001770073323946227320477038588039138137126030545273034746208 : Int) * 47246432579648978268760788730840434520105674668122952966857888458140523236665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH3)) = q11EdgeS001G034082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 2 3 q11EdgeS001G034082P01LogH3 q11EdgeS001G034082P01LogH2 q11EdgeS001G034082P01LogH3_exact hBridge32
theorem q11EdgeS001G034082P01LogH1_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 1 5 = q11EdgeS001G034082P01LogH1 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH1 = N3.frac (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717) (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P01LogH2 = N3.frac (9450524519015954001770073323946227320477038588039138137126030545273034746208) (47246432579648978268760788730840434520105674668122952966857888458140523236665) := rfl
  have hInt19 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47246432579648978268760788730840434520105674668122952966857888458140523236665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46957155583561378028301962942260685967601103652755375316924190932392439879337795288901805511062959597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (911363343250137050025 : Int) * (9450524519015954001770073323946227320477038588039138137126030545273034746208 : Int) * (46957155583561378028301962942260685967601103652755375316924190932392439879337795288901805511062959597 : Int) = (1722572324223554646752596938356123090521548347201507091130034574584865001258383714587958735011040 : Int) * 4969386366303960482999209 * 47246432579648978268760788730840434520105674668122952966857888458140523236665 := rfl
  have hBridge23 : ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH2) = N3.frac (1722572324223554646752596938356123090521548347201507091130034574584865001258383714587958735011040) (46957155583561378028301962942260685967601103652755375316924190932392439879337795288901805511062959597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46957155583561378028301962942260685967601103652755375316924190932392439879337795288901805511062959597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46957155583561378028301962942260685967601103652755375316924190932392439879337795288901805511062959597 + (1722572324223554646752596938356123090521548347201507091130034574584865001258383714587958735011040 : Int) * 3) * (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 : Int) = (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717 : Int) * 3 * 46957155583561378028301962942260685967601103652755375316924190932392439879337795288901805511062959597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH2)) = N3.frac (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717) (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717 : Int) * 140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 = (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717 : Int) * 140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH2)) = q11EdgeS001G034082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 1 4 q11EdgeS001G034082P01LogH2 q11EdgeS001G034082P01LogH1 q11EdgeS001G034082P01LogH2_exact hBridge32
theorem q11EdgeS001G034082P01LogH0_exact : hsum (q11EdgeS001G034082P01LogY ^ 2) 0 6 = q11EdgeS001G034082P01LogH0 := by
  have hBridge1 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt2 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge6 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge8 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P01LogH0 = N3.frac (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748) (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P01LogH1 = N3.frac (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717) (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791) := rfl
  have hInt19 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (911363343250137050025 : Int) * (46962323300534048692242220733075754336872668297796979838197581036116194474341570440045569387267992717 : Int) * (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) = (14266579989989507104734185633329002780541828426629101470901540430223134488679683076350305724405919777522478474444521555975 : Int) * 4969386366303960482999209 * 140871466750684134084905888826782057902803310958266125950772572797177319638013385866705416533188878791 := rfl
  have hBridge23 : ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH1) = N3.frac (14266579989989507104734185633329002780541828426629101470901540430223134488679683076350305724405919777522478474444521555975) (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 + (14266579989989507104734185633329002780541828426629101470901540430223134488679683076350305724405919777522478474444521555975 : Int) * 1) * (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) = (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748 : Int) * 1 * 233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH1)) = N3.frac (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748) (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748 : Int) * 233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 = (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748 : Int) * 233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P01LogY ^ 2) * q11EdgeS001G034082P01LogH1)) = q11EdgeS001G034082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 0 5 q11EdgeS001G034082P01LogH1 q11EdgeS001G034082P01LogH0 q11EdgeS001G034082P01LogH1_exact hBridge32
theorem q11EdgeS001G034082P01LogP0_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P01LogP0 := by
  have hBridge1 : q11EdgeS001G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P01LogP1_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P01LogP1 := by
  have hBridge1 : q11EdgeS001G034082P01LogP1 = N3.frac (911363343250137050025) (4969386366303960482999209) := rfl
  have hBridge2 : q11EdgeS001G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt4 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge8 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge10 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (911363343250137050025 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 1 * 4969386366303960482999209 := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogP0 * (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (911363343250137050025 : Int) * 4969386366303960482999209 = (911363343250137050025 : Int) * 4969386366303960482999209 := rfl
  have hBridge19 : (q11EdgeS001G034082P01LogP0 * (q11EdgeS001G034082P01LogY ^ 2)) = q11EdgeS001G034082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 0 q11EdgeS001G034082P01LogP0 q11EdgeS001G034082P01LogP1 q11EdgeS001G034082P01LogP0_exact hBridge19
theorem q11EdgeS001G034082P01LogP2_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P01LogP2 := by
  have hBridge1 : q11EdgeS001G034082P01LogP2 = N3.frac (830583143420067125300453010945209352500625) (24694800857607680116130479961994100423515894625681) := rfl
  have hBridge2 : q11EdgeS001G034082P01LogP1 = N3.frac (911363343250137050025) (4969386366303960482999209) := rfl
  have hBridge3 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt4 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge8 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge10 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge9.trans hBridge8
  have hInt11 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24694800857607680116130479961994100423515894625681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (911363343250137050025 : Int) * (911363343250137050025 : Int) * (24694800857607680116130479961994100423515894625681 : Int) = (830583143420067125300453010945209352500625 : Int) * 4969386366303960482999209 * 4969386366303960482999209 := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogP1 * (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (830583143420067125300453010945209352500625) (24694800857607680116130479961994100423515894625681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24694800857607680116130479961994100423515894625681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24694800857607680116130479961994100423515894625681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (830583143420067125300453010945209352500625 : Int) * 24694800857607680116130479961994100423515894625681 = (830583143420067125300453010945209352500625 : Int) * 24694800857607680116130479961994100423515894625681 := rfl
  have hBridge19 : (q11EdgeS001G034082P01LogP1 * (q11EdgeS001G034082P01LogY ^ 2)) = q11EdgeS001G034082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 1 q11EdgeS001G034082P01LogP1 q11EdgeS001G034082P01LogP2 q11EdgeS001G034082P01LogP1_exact hBridge19
theorem q11EdgeS001G034082P01LogP3_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P01LogP3 := by
  have hBridge1 : q11EdgeS001G034082P01LogP3 = N3.frac (756963030434520445893807815579578943283798713929921694468765625) (122718006700386956542235814885299829922352401735384293420410099891274086329) := rfl
  have hBridge2 : q11EdgeS001G034082P01LogP2 = N3.frac (830583143420067125300453010945209352500625) (24694800857607680116130479961994100423515894625681) := rfl
  have hBridge3 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt4 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge8 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge10 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge9.trans hBridge8
  have hInt11 : (24694800857607680116130479961994100423515894625681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122718006700386956542235814885299829922352401735384293420410099891274086329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (830583143420067125300453010945209352500625 : Int) * (911363343250137050025 : Int) * (122718006700386956542235814885299829922352401735384293420410099891274086329 : Int) = (756963030434520445893807815579578943283798713929921694468765625 : Int) * 24694800857607680116130479961994100423515894625681 * 4969386366303960482999209 := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogP2 * (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (756963030434520445893807815579578943283798713929921694468765625) (122718006700386956542235814885299829922352401735384293420410099891274086329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122718006700386956542235814885299829922352401735384293420410099891274086329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122718006700386956542235814885299829922352401735384293420410099891274086329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (756963030434520445893807815579578943283798713929921694468765625 : Int) * 122718006700386956542235814885299829922352401735384293420410099891274086329 = (756963030434520445893807815579578943283798713929921694468765625 : Int) * 122718006700386956542235814885299829922352401735384293420410099891274086329 := rfl
  have hBridge19 : (q11EdgeS001G034082P01LogP2 * (q11EdgeS001G034082P01LogY ^ 2)) = q11EdgeS001G034082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 2 q11EdgeS001G034082P01LogP2 q11EdgeS001G034082P01LogP3 q11EdgeS001G034082P01LogP2_exact hBridge19
theorem q11EdgeS001G034082P01LogP4_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P01LogP4 := by
  have hBridge1 : q11EdgeS001G034082P01LogP4 = N3.frac (689868358133559795582506552067557259686895306170890299877598336317150767940625390625) (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761) := rfl
  have hBridge2 : q11EdgeS001G034082P01LogP3 = N3.frac (756963030434520445893807815579578943283798713929921694468765625) (122718006700386956542235814885299829922352401735384293420410099891274086329) := rfl
  have hBridge3 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt4 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge8 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge10 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge9.trans hBridge8
  have hInt11 : (122718006700386956542235814885299829922352401735384293420410099891274086329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (756963030434520445893807815579578943283798713929921694468765625 : Int) * (911363343250137050025 : Int) * (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 : Int) = (689868358133559795582506552067557259686895306170890299877598336317150767940625390625 : Int) * 122718006700386956542235814885299829922352401735384293420410099891274086329 * 4969386366303960482999209 := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogP3 * (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (689868358133559795582506552067557259686895306170890299877598336317150767940625390625) (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (689868358133559795582506552067557259686895306170890299877598336317150767940625390625 : Int) * 609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 = (689868358133559795582506552067557259686895306170890299877598336317150767940625390625 : Int) * 609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 := rfl
  have hBridge19 : (q11EdgeS001G034082P01LogP3 * (q11EdgeS001G034082P01LogY ^ 2)) = q11EdgeS001G034082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 3 q11EdgeS001G034082P01LogP3 q11EdgeS001G034082P01LogP4 q11EdgeS001G034082P01LogP3_exact hBridge19
theorem q11EdgeS001G034082P01LogP5_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P01LogP5 := by
  have hBridge1 : q11EdgeS001G034082P01LogP5 = N3.frac (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625) (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049) := rfl
  have hBridge2 : q11EdgeS001G034082P01LogP4 = N3.frac (689868358133559795582506552067557259686895306170890299877598336317150767940625390625) (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761) := rfl
  have hBridge3 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt4 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge8 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge10 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge9.trans hBridge8
  have hInt11 : (609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (689868358133559795582506552067557259686895306170890299877598336317150767940625390625 : Int) * (911363343250137050025 : Int) * (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 : Int) = (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625 : Int) * 609833189396901013354570947302086830748066281204615263856158323797304414017373964790932539104713761 * 4969386366303960482999209 := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogP4 * (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625) (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625 : Int) * 3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 = (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625 : Int) * 3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 := rfl
  have hBridge19 : (q11EdgeS001G034082P01LogP4 * (q11EdgeS001G034082P01LogY ^ 2)) = q11EdgeS001G034082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 4 q11EdgeS001G034082P01LogP4 q11EdgeS001G034082P01LogP5 q11EdgeS001G034082P01LogP4_exact hBridge19
theorem q11EdgeS001G034082P01LogP6_exact : (q11EdgeS001G034082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P01LogP6 := by
  have hBridge1 : q11EdgeS001G034082P01LogP6 = N3.frac (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625) (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241) := rfl
  have hBridge2 : q11EdgeS001G034082P01LogP5 = N3.frac (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625) (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049) := rfl
  have hBridge3 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hInt4 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge8 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge10 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge9.trans hBridge8
  have hInt11 : (3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (628720733271083931801588665830642761461580876968763960019326188736506898533605497416512238939550791015625 : Int) * (911363343250137050025 : Int) * (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 : Int) = (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625 : Int) * 3030496737108620849213818921972326666765736553045342675950132716418195378521746290304053493190715516046518080731874734415049 * 4969386366303960482999209 := rfl
  have hBridge15 : (q11EdgeS001G034082P01LogP5 * (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625) (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625 : Int) * 15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 = (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625 : Int) * 15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 := rfl
  have hBridge19 : (q11EdgeS001G034082P01LogP5 * (q11EdgeS001G034082P01LogY ^ 2)) = q11EdgeS001G034082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01LogY ^ 2) 5 q11EdgeS001G034082P01LogP5 q11EdgeS001G034082P01LogP6 q11EdgeS001G034082P01LogP5_exact hBridge19
def q11EdgeS001G034082P01LogPositive : QI := ⟨((777014278851 : Rat) / 549755813888), ((194253569713 : Rat) / 137438953472)⟩
theorem q11EdgeS001G034082P01LogPositive_exact : logPos q11EdgeS001G034082P01LogArgument q11EdgeS001G034082P01LogK = q11EdgeS001G034082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P01LogArgument q11EdgeS001G034082P01LogK q11EdgeS001G034082P01LogDown q11EdgeS001G034082P01LogUp q11EdgeS001G034082P01LogY q11EdgeS001G034082P01LogH0 q11EdgeS001G034082P01LogP6 q11EdgeS001G034082P01LogPositive
    q11EdgeS001G034082P01LogDown_exact q11EdgeS001G034082P01LogUp_exact q11EdgeS001G034082P01LogY_exact q11EdgeS001G034082P01LogH0_exact q11EdgeS001G034082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01LogDown = N3.frac (1129700422771) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P01LogUp = N3.frac (282425105693) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G034082P01LogY = N3.frac (30188794995) (2229212050547) := rfl
  have hBridge7 : q11EdgeS001G034082P01LogH0 = N3.frac (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748) (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773) := rfl
  have hBridge8 : q11EdgeS001G034082P01LogP6 = N3.frac (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625) (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129700422771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129700422770 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2229212050547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2229212050546 rfl
  have hInt15 : (0 : Int) * 2229212050547 ≤ (30188794995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30188794995 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G034082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30188794995 : Int) * (233362515337353794896568791177502482343742256412918015149631120704631267280663144036488469281409500655359414694828799071514748 : Int) * (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) = (7044933135036916979917792465772587095578842099968306029094518152824213275002990782969707198817826379929963518265377101792005071491086260 : Int) * 2229212050547 * 233348248757363805389464056991869153340961714584491386048160219164201044146174464353412118975685094735581892216354354549958773 := rfl
  have hBridge21 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0) = N3.frac (7044933135036916979917792465772587095578842099968306029094518152824213275002990782969707198817826379929963518265377101792005071491086260) (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7044933135036916979917792465772587095578842099968306029094518152824213275002990782969707198817826379929963518265377101792005071491086260 : Int) * (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) = (14089866270073833959835584931545174191157684199936612058189036305648426550005981565939414397635652759859927036530754203584010142982172520 : Int) * 1 * 520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) = N3.frac (14089866270073833959835584931545174191157684199936612058189036305648426550005981565939414397635652759859927036530754203584010142982172520) (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33571285156189494614456725665819296977076214062335610003891163563514519715102262972237911218911344938419520383090314270300334614031149516091162428149805252893827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30188794995 : Int) * (572993029444612726830263662537352131403730410700744027119050541004123168028924721590948534931252913990941534397678711181640625 : Int) * (33571285156189494614456725665819296977076214062335610003891163563514519715102262972237911218911344938419520383090314270300334614031149516091162428149805252893827 : Int) = (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * 2229212050547 * 15059709168516217961085556863513947617829396138147974893785551399927980426690075391813192459456483138558677765221445637136316327788370103593744696241 := rfl
  have hBridge31 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) = N3.frac (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875) (33571285156189494614456725665819296977076214062335610003891163563514519715102262972237911218911344938419520383090314270300334614031149516091162428149805252893827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2229212050547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30188794995 : Int) * (30188794995 : Int) * (4969386366303960482999209 : Int) = (911363343250137050025 : Int) * 2229212050547 * 2229212050547 := rfl
  have hBridge36 : (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) = N3.frac (911363343250137050025) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G034082P01LogY ^ 2) = (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogY) := pow_two q11EdgeS001G034082P01LogY
  have hBridge38 : (q11EdgeS001G034082P01LogY ^ 2) = N3.frac (911363343250137050025) (4969386366303960482999209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4969386366303960482999209 - (911363343250137050025 : Int) * 1) * (4969386366303960482999209 : Int) = (4968475002960710345949184 : Int) * 1 * 4969386366303960482999209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2)) = N3.frac (4968475002960710345949184) (4969386366303960482999209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33571285156189494614456725665819296977076214062335610003891163563514519715102262972237911218911344938419520383090314270300334614031149516091162428149805252893827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4969386366303960482999209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33565128331901367381746507239946883875542703291683769297249977470283475507470390694326638055765048815449593852946014002935111048198118698310282041295477514698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4968475002960710345949184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * 4969386366303960482999209 * (33565128331901367381746507239946883875542703291683769297249977470283475507470390694326638055765048815449593852946014002935111048198118698310282041295477514698752 : Int) = (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * 33571285156189494614456725665819296977076214062335610003891163563514519715102262972237911218911344938419520383090314270300334614031149516091162428149805252893827 * (4968475002960710345949184 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))) = N3.frac (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875) (33565128331901367381746507239946883875542703291683769297249977470283475507470390694326638055765048815449593852946014002935111048198118698310282041295477514698752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33565128331901367381746507239946883875542703291683769297249977470283475507470390694326638055765048815449593852946014002935111048198118698310282041295477514698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * (16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 : Int) = (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * 1 * 33565128331901367381746507239946883875542703291683769297249977470283475507470390694326638055765048815449593852946014002935111048198118698310282041295477514698752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2)))) = N3.frac (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875) (16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G034082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G034082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G034082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G034082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((282425105693 : Int) * 1099511627776 - (1129700422771 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G034082P01LogUp - q11EdgeS001G034082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129700422771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129700422771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129700422771 : Int) = (1 : Int) * 1099511627776 * (1129700422771 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G034082P01LogUp - q11EdgeS001G034082P01LogDown) / q11EdgeS001G034082P01LogDown) = N3.frac (1) (1129700422771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14089866270073833959835584931545174191157684199936612058189036305648426550005981565939414397635652759859927036530754203584010142982172520 : Int) * 16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 - (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * 520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831) * (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) = (35002574178960552511219741849954442088599891056793697551286050910676699841786367542805809611630660305233673844830027664755172724901875863813954353093791492877465 : Int) * 520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 * 16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) = N3.frac (35002574178960552511219741849954442088599891056793697551286050910676699841786367542805809611630660305233673844830027664755172724901875863813954353093791492877465) (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G034082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((35002574178960552511219741849954442088599891056793697551286050910676699841786367542805809611630660305233673844830027664755172724901875863813954353093791492877465 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952) * (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 : Int) = (870920075151922165939752330852080455731070367321304554977352171631426489773895152419122516363054662803561272433707263448787396515087921101653412191619817150510005027951789747309 : Int) * 1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogK : Rat) * L2.lo)) = N3.frac (870920075151922165939752330852080455731070367321304554977352171631426489773895152419122516363054662803561272433707263448787396515087921101653412191619817150510005027951789747309) (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14089866270073833959835584931545174191157684199936612058189036305648426550005981565939414397635652759859927036530754203584010142982172520 : Int) * 16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 + (17297969099467412317446765870137985025073518946891915728667737241417315769355146650396595568635190638968901268962263415738363035888671875 : Int) * 520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831) * (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) = (35002574178960552511222405737195760070096777858737698800979912232594521196808582374340987878259140997817834920547597484113573935697296052379978061001318348346215 : Int) * 520182728103954413278326220436198307825522039617914998777477429059821536116052048486879186237947299269650464710861629275086255713642098831 * 16782564165950683690873253619973441937771351645841884648624988735141737753735195347163319027882524407724796926473007001467555524099059349155141020647738757349376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) = N3.frac (35002574178960552511222405737195760070096777858737698800979912232594521196808582374340987878259140997817834920547597484113573935697296052379978061001318348346215) (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129700422771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((35002574178960552511222405737195760070096777858737698800979912232594521196808582374340987878259140997817834920547597484113573935697296052379978061001318348346215 : Int) * 1129700422771 + (1 : Int) * 1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952) * (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) = (35002574180104446427459484415368063052441870255118451714534426795388579712873910259251030199608236621495314305909350280931162566080795140185001270231626101805927 : Int) * 1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 * 1129700422771 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogUp - q11EdgeS001G034082P01LogDown) / q11EdgeS001G034082P01LogDown)) = N3.frac (35002574180104446427459484415368063052441870255118451714534426795388579712873910259251030199608236621495314305909350280931162566080795140185001270231626101805927) (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G034082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((35002574180104446427459484415368063052441870255118451714534426795388579712873910259251030199608236621495314305909350280931162566080795140185001270231626101805927 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952) * (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 : Int) = (870920075152467617065290325926815156054287978756146027708782780399017742151870516618597350901539615920800648306974070706900117275364602217088559700169073355448108568934871454611 : Int) * 1292257440778202644197240528737955029208394076729825117944124132605913807037610041731575565146954379394809363338421539113001775355627569884945858589875884315901952 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogUp - q11EdgeS001G034082P01LogDown) / q11EdgeS001G034082P01LogDown)) + ((q11EdgeS001G034082P01LogK : Rat) * L2.hi)) = N3.frac (870920075152467617065290325926815156054287978756146027708782780399017742151870516618597350901539615920800648306974070706900117275364602217088559700169073355448108568934871454611) (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1554028557702 : Int) * 616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 ≤ (870920075151922165939752330852080455731070367321304554977352171631426489773895152419122516363054662803561272433707263448787396515087921101653412191619817150510005027951789747309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332239312146519107707054657152777066200061832411583526985420173579631557780231326568268354102046726644810298607865127292467929993458568542274048443366278105216724316226305654784 rfl
  have hInt114 : (870920075151922165939752330852080455731070367321304554977352171631426489773895152419122516363054662803561272433707263448787396515087921101653412191619817150510005027951789747309 : Int) * 1099511627776 < ((1554028557702 : Int)+1) * 616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283957053581002142158115120115611219059372904188255262927816507693787730396119286897792076971597138651939466472787843552278552548401806807221771883379653670783275683773694345215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogK : Rat) * L2.lo))) = N3.frac (1554028557702) 1099511627776 := root129_rdn_cert (1554028557702 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1554028557704 : Int)-1) * 616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 < (870920075152467617065290325926815156054287978756146027708782780399017742151870516618597350901539615920800648306974070706900117275364602217088559700169073355448108568934871454611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315772801331530146198906003616938055533845739260130260317058669032335771794891200860064441847314395205949264645181141271683380818576588880441794282182820001954419588657510875135 rfl
  have hInt118 : (870920075152467617065290325926815156054287978756146027708782780399017742151870516618597350901539615920800648306974070706900117275364602217088559700169073355448108568934871454611 : Int) * 1099511627776 ≤ (1554028557704 : Int) * 616196365727521249865169777268388285259434736599838789913236681273419288176350613466060431073643865296749765080652970844746482541860375349495820326745931776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300423564395991103666263773651450229725588997339708529596178012241083516381459412605995989226329470090800500435471829573063101723283786469054026044563111774045580411342489124864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogUp - q11EdgeS001G034082P01LogDown) / q11EdgeS001G034082P01LogDown)) + ((q11EdgeS001G034082P01LogK : Rat) * L2.hi))) = N3.frac (1554028557704) 1099511627776 := root129_rup_cert (1554028557704 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G034082P01LogPositive.lo = N3.frac (777014278851) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G034082P01LogPositive.hi = N3.frac (194253569713) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1554028557702 : Int) * 549755813888 = (777014278851 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogK : Rat) * L2.lo))) = q11EdgeS001G034082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1554028557704 : Int) * 137438953472 = (194253569713 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P01LogY * q11EdgeS001G034082P01LogP6) / ((1 : Rat) - (q11EdgeS001G034082P01LogY ^ 2))))) + ((q11EdgeS001G034082P01LogUp - q11EdgeS001G034082P01LogDown) / q11EdgeS001G034082P01LogDown)) + ((q11EdgeS001G034082P01LogK : Rat) * L2.hi))) = q11EdgeS001G034082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G034082P01LogValue : QI := ⟨((777014278851 : Rat) / 549755813888), ((194253569713 : Rat) / 137438953472)⟩
theorem q11EdgeS001G034082P01LogValue_exact : logI q11EdgeS001G034082P01LogArgument = q11EdgeS001G034082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P01LogArgument q11EdgeS001G034082P01LogK q11EdgeS001G034082P01LogPositive q11EdgeS001G034082P01LogValue q11EdgeS001G034082P01LogK_exact q11EdgeS001G034082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01LogArgument = N3.frac (41367664615005779249896855153609169683729) (10065550862267986840708182519556506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10065550862267986840708182519556506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10065550862267986840708182519556506249999 rfl
  have hInt7 : (0 : Int) * 10065550862267986840708182519556506250000 < (41367664615005779249896855153609169683729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41367664615005779249896855153609169683728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P01LogPositive.lo = N3.frac (777014278851) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082P01LogPositive.hi = N3.frac (194253569713) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G034082P01LogValue.lo = N3.frac (777014278851) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082P01LogValue.hi = N3.frac (194253569713) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (777014278851 : Int) * 549755813888 = (777014278851 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082P01LogPositive.lo = q11EdgeS001G034082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194253569713 : Int) * 137438953472 = (194253569713 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G034082P01LogPositive.hi = q11EdgeS001G034082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P01AtanMagnitude : Rat := ((28995449229627141361 : Rat) / 1871357085000000000)
def q11EdgeS001G034082P01AtanReduced : Rat := ((1871357085000000000 : Rat) / 28995449229627141361)
def q11EdgeS001G034082P01AtanRatio : Rat := ((1871357085000000000 : Rat) / 28995449229627141361)
def q11EdgeS001G034082P01AtanDown : Rat := ((70962131277 : Rat) / 1099511627776)
def q11EdgeS001G034082P01AtanUp : Rat := ((35481065639 : Rat) / 549755813888)
def q11EdgeS001G034082P01AtanIndex : Nat := 0
theorem q11EdgeS001G034082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P01AtanArgument = q11EdgeS001G034082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P01AtanArgument = N3.frac (28995449229627141361) (1871357085000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1871357085000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871357084999999999 rfl
  have hInt5 : (0 : Int) * 1871357085000000000 ≤ (28995449229627141361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28995449229627141361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P01AtanMagnitude = N3.frac (28995449229627141361) (1871357085000000000) := rfl
  have hInt8 : (1871357085000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1871357085000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28995449229627141361 : Int) * 1871357085000000000 = (28995449229627141361 : Int) * 1871357085000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P01AtanArgument = q11EdgeS001G034082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P01AtanMagnitude = q11EdgeS001G034082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P01AtanMagnitude = N3.frac (28995449229627141361) (1871357085000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1871357085000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871357084999999999 rfl
  have hInt5 : (1 : Int) * 1871357085000000000 < (28995449229627141361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27124092144627141360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1871357085000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1871357085000000000 * (28995449229627141361 : Int) = (1871357085000000000 : Int) * 1 * (28995449229627141361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P01AtanMagnitude) = N3.frac (1871357085000000000) (28995449229627141361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P01AtanReduced = N3.frac (1871357085000000000) (28995449229627141361) := rfl
  have hInt14 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1871357085000000000 : Int) * 28995449229627141361 = (1871357085000000000 : Int) * 28995449229627141361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P01AtanMagnitude) = q11EdgeS001G034082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P01AtanIndex_exact : atIdx q11EdgeS001G034082P01AtanReduced = q11EdgeS001G034082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P01AtanReduced = N3.frac (1871357085000000000) (28995449229627141361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (28995449229627141361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28995449229627141360 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1871357085000000000 : Int) * 8 < (1 : Int) * 28995449229627141361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14024592549627141360 rfl
  have hBridge13 : q11EdgeS001G034082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P01AtanIndex]
theorem q11EdgeS001G034082P01AtanRatio_exact : (q11EdgeS001G034082P01AtanReduced - (q11EdgeS001G034082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P01AtanReduced * ((q11EdgeS001G034082P01AtanIndex : Rat) / 4)) = q11EdgeS001G034082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P01AtanReduced = N3.frac (1871357085000000000) (28995449229627141361) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1871357085000000000 : Int) * 1 - (0 : Int) * 28995449229627141361) * (28995449229627141361 : Int) = (1871357085000000000 : Int) * 28995449229627141361 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P01AtanReduced - ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1871357085000000000) (28995449229627141361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1871357085000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 28995449229627141361 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P01AtanReduced * ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P01AtanReduced * ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1871357085000000000 : Int) * 1 * (28995449229627141361 : Int) = (1871357085000000000 : Int) * 28995449229627141361 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P01AtanReduced - ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P01AtanReduced * ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1871357085000000000) (28995449229627141361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P01AtanRatio = N3.frac (1871357085000000000) (28995449229627141361) := rfl
  have hInt35 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28995449229627141361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1871357085000000000 : Int) * 28995449229627141361 = (1871357085000000000 : Int) * 28995449229627141361 := rfl
  have hBridge38 : ((q11EdgeS001G034082P01AtanReduced - ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P01AtanReduced * ((q11EdgeS001G034082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P01AtanDown_exact : rdn q11EdgeS001G034082P01AtanRatio = q11EdgeS001G034082P01AtanDown := by
  have hBridge1 : q11EdgeS001G034082P01AtanRatio = N3.frac (1871357085000000000) (28995449229627141361) := rfl
  have hInt2 : 0 < (28995449229627141361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70962131277 : Int) * 28995449229627141361 ≤ (1871357085000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10110669938481552003 rfl
  have hInt4 : (1871357085000000000 : Int) * 1099511627776 < ((70962131277 : Int)+1) * 28995449229627141361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18884779291145589357 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P01AtanRatio) = N3.frac (70962131277) 1099511627776 := root129_rdn_cert (70962131277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70962131277 : Int) * 1099511627776 = (70962131277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P01AtanRatio) = q11EdgeS001G034082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P01AtanUp_exact : rup q11EdgeS001G034082P01AtanRatio = q11EdgeS001G034082P01AtanUp := by
  have hBridge1 : q11EdgeS001G034082P01AtanRatio = N3.frac (1871357085000000000) (28995449229627141361) := rfl
  have hInt2 : 0 < (28995449229627141361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70962131278 : Int)-1) * 28995449229627141361 < (1871357085000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10110669938481552002 rfl
  have hInt4 : (1871357085000000000 : Int) * 1099511627776 ≤ (70962131278 : Int) * 28995449229627141361 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18884779291145589358 rfl
  have hBridge5 : (rup q11EdgeS001G034082P01AtanRatio) = N3.frac (70962131278) 1099511627776 := root129_rup_cert (70962131278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P01AtanUp = N3.frac (35481065639) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70962131278 : Int) * 549755813888 = (35481065639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P01AtanRatio) = q11EdgeS001G034082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P01AtanH0 : Rat := ((992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G034082P01AtanH1 : Rat := ((820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G034082P01AtanH2 : Rat := ((135643754380721259569084988496075642965108939775657266323291848192103983157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G034082P01AtanH3 : Rat := ((16024611892195436776259069636963473649956147973111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G034082P01AtanH4 : Rat := ((13252863399082553286911375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P01AtanP1 : Rat := ((5035624075374181650729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082P01AtanP2 : Rat := ((25357509828488081882808399309092279346231441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082P01AtanP3 : Rat := ((127690886983872020865641816322290613452410637005904148518660370489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082P01AtanP4 : Rat := ((643003304701869671864603683366837558599002388113101913262169376794689440164288736936481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082P01AtanP5 : Rat := ((3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082P01AtanP6 : Rat := ((16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082P01AtanH6_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 6 0 = q11EdgeS001G034082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P01AtanH5_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 5 1 = q11EdgeS001G034082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5035624075374181650729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH6)) = q11EdgeS001G034082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P01AtanDown ^ 2) 5 0 q11EdgeS001G034082P01AtanH6 q11EdgeS001G034082P01AtanH5 q11EdgeS001G034082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e9bf313e69b2c44 : q11EdgeS001G034082P01AtanH4 = N3.frac (13252863399082553286911375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanH4_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 4 2 = q11EdgeS001G034082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH4 = N3.frac (13252863399082553286911375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e9bf313e69b2c44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5035624075374181650729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5035624075374181650729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH5) = N3.frac (-5035624075374181650729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5035624075374181650729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252863399082553286911375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH5)) = N3.frac (13252863399082553286911375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252863399082553286911375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252863399082553286911375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH5)) = q11EdgeS001G034082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P01AtanDown ^ 2) 4 1 q11EdgeS001G034082P01AtanH5 q11EdgeS001G034082P01AtanH4 q11EdgeS001G034082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3d9b15bb37e0e9b : q11EdgeS001G034082P01AtanH3 = N3.frac (16024611892195436776259069636963473649956147973111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanH3_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 3 3 = q11EdgeS001G034082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH3 = N3.frac (16024611892195436776259069636963473649956147973111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3d9b15bb37e0e9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P01AtanH4 = N3.frac (13252863399082553286911375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e9bf313e69b2c44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5035624075374181650729 : Int) * (13252863399082553286911375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7415159777785046283066217559377080894158571375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH4) = N3.frac (-7415159777785046283066217559377080894158571375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7415159777785046283066217559377080894158571375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16024611892195436776259069636963473649956147973111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH4)) = N3.frac (16024611892195436776259069636963473649956147973111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16024611892195436776259069636963473649956147973111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16024611892195436776259069636963473649956147973111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH4)) = q11EdgeS001G034082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P01AtanDown ^ 2) 3 2 q11EdgeS001G034082P01AtanH4 q11EdgeS001G034082P01AtanH3 q11EdgeS001G034082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d726f68ce7b96f24 : q11EdgeS001G034082P01AtanH2 = N3.frac (135643754380721259569084988496075642965108939775657266323291848192103983157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanH2_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 2 4 = q11EdgeS001G034082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH2 = N3.frac (135643754380721259569084988496075642965108939775657266323291848192103983157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d726f68ce7b96f24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P01AtanH3 = N3.frac (16024611892195436776259069636963473649956147973111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3d9b15bb37e0e9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5035624075374181650729 : Int) * (16024611892195436776259069636963473649956147973111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-80693921442866761765783812225816550721464056753078690414365861485547919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH3) = N3.frac (-80693921442866761765783812225816550721464056753078690414365861485547919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-80693921442866761765783812225816550721464056753078690414365861485547919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135643754380721259569084988496075642965108939775657266323291848192103983157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH3)) = N3.frac (135643754380721259569084988496075642965108939775657266323291848192103983157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135643754380721259569084988496075642965108939775657266323291848192103983157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135643754380721259569084988496075642965108939775657266323291848192103983157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH3)) = q11EdgeS001G034082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P01AtanDown ^ 2) 2 3 q11EdgeS001G034082P01AtanH3 q11EdgeS001G034082P01AtanH2 q11EdgeS001G034082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_157a11dba6f4b193 : q11EdgeS001G034082P01AtanH1 = N3.frac (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanH1_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 1 5 = q11EdgeS001G034082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH1 = N3.frac (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_157a11dba6f4b193
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P01AtanH2 = N3.frac (135643754380721259569084988496075642965108939775657266323291848192103983157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d726f68ce7b96f24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5035624075374181650729 : Int) * (135643754380721259569084988496075642965108939775657266323291848192103983157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-683050955233702094475665799831120858947762521355159328482825646851196966826534447496302272771453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH2) = N3.frac (-683050955233702094475665799831120858947762521355159328482825646851196966826534447496302272771453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-683050955233702094475665799831120858947762521355159328482825646851196966826534447496302272771453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH2)) = N3.frac (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH2)) = q11EdgeS001G034082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P01AtanDown ^ 2) 1 4 q11EdgeS001G034082P01AtanH2 q11EdgeS001G034082P01AtanH1 q11EdgeS001G034082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bbf0bc14e5d292fb : q11EdgeS001G034082P01AtanH0 = N3.frac (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanH0_exact : hsum (-q11EdgeS001G034082P01AtanDown ^ 2) 0 6 = q11EdgeS001G034082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge8 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (-5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P01AtanH0 = N3.frac (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbf0bc14e5d292fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P01AtanH1 = N3.frac (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_157a11dba6f4b193
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5035624075374181650729 : Int) * (820305855963849275438656359475784201545197953543245838444162542071001003525067008416351496652267401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1376917305820661713452474193553566778990691189713020566824289940794543133928701119796677447114669255648704736135631528443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH1) = N3.frac (-1376917305820661713452474193553566778990691189713020566824289940794543133928701119796677447114669255648704736135631528443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1376917305820661713452474193553566778990691189713020566824289940794543133928701119796677447114669255648704736135631528443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH1)) = N3.frac (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P01AtanDown ^ 2)) * q11EdgeS001G034082P01AtanH1)) = q11EdgeS001G034082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P01AtanDown ^ 2) 0 5 q11EdgeS001G034082P01AtanH1 q11EdgeS001G034082P01AtanH0 q11EdgeS001G034082P01AtanH1_exact hBridge33
theorem q11EdgeS001G034082P01AtanP0_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f999b9302b0bc13 : q11EdgeS001G034082P01AtanP1 = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanP1_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP1 = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f999b9302b0bc13
  have hBridge2 : q11EdgeS001G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge10 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5035624075374181650729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01AtanP0 * (q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5035624075374181650729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5035624075374181650729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P01AtanP0 * (q11EdgeS001G034082P01AtanDown ^ 2)) = q11EdgeS001G034082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01AtanDown ^ 2) 0 q11EdgeS001G034082P01AtanP0 q11EdgeS001G034082P01AtanP1 q11EdgeS001G034082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec2fe35bb745969f : q11EdgeS001G034082P01AtanP2 = N3.frac (25357509828488081882808399309092279346231441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanP2_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP2 = N3.frac (25357509828488081882808399309092279346231441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec2fe35bb745969f
  have hBridge2 : q11EdgeS001G034082P01AtanP1 = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f999b9302b0bc13
  have hBridge3 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge10 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5035624075374181650729 : Int) * (5035624075374181650729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25357509828488081882808399309092279346231441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01AtanP1 * (q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (25357509828488081882808399309092279346231441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25357509828488081882808399309092279346231441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25357509828488081882808399309092279346231441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P01AtanP1 * (q11EdgeS001G034082P01AtanDown ^ 2)) = q11EdgeS001G034082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01AtanDown ^ 2) 1 q11EdgeS001G034082P01AtanP1 q11EdgeS001G034082P01AtanP2 q11EdgeS001G034082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f61682b2a115c0a3 : q11EdgeS001G034082P01AtanP3 = N3.frac (127690886983872020865641816322290613452410637005904148518660370489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanP3_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP3 = N3.frac (127690886983872020865641816322290613452410637005904148518660370489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f61682b2a115c0a3
  have hBridge2 : q11EdgeS001G034082P01AtanP2 = N3.frac (25357509828488081882808399309092279346231441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec2fe35bb745969f
  have hBridge3 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge10 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25357509828488081882808399309092279346231441 : Int) * (5035624075374181650729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (127690886983872020865641816322290613452410637005904148518660370489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01AtanP2 * (q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (127690886983872020865641816322290613452410637005904148518660370489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127690886983872020865641816322290613452410637005904148518660370489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (127690886983872020865641816322290613452410637005904148518660370489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P01AtanP2 * (q11EdgeS001G034082P01AtanDown ^ 2)) = q11EdgeS001G034082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01AtanDown ^ 2) 2 q11EdgeS001G034082P01AtanP2 q11EdgeS001G034082P01AtanP3 q11EdgeS001G034082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb70f5100fc237a8 : q11EdgeS001G034082P01AtanP4 = N3.frac (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanP4_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP4 = N3.frac (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb70f5100fc237a8
  have hBridge2 : q11EdgeS001G034082P01AtanP3 = N3.frac (127690886983872020865641816322290613452410637005904148518660370489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f61682b2a115c0a3
  have hBridge3 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge10 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127690886983872020865641816322290613452410637005904148518660370489 : Int) * (5035624075374181650729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01AtanP3 * (q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P01AtanP3 * (q11EdgeS001G034082P01AtanDown ^ 2)) = q11EdgeS001G034082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01AtanDown ^ 2) 3 q11EdgeS001G034082P01AtanP3 q11EdgeS001G034082P01AtanP4 q11EdgeS001G034082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9fa8abecc369c3d : q11EdgeS001G034082P01AtanP5 = N3.frac (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanP5_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP5 = N3.frac (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9fa8abecc369c3d
  have hBridge2 : q11EdgeS001G034082P01AtanP4 = N3.frac (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb70f5100fc237a8
  have hBridge3 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge10 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (643003304701869671864603683366837558599002388113101913262169376794689440164288736936481 : Int) * (5035624075374181650729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01AtanP4 * (q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P01AtanP4 * (q11EdgeS001G034082P01AtanDown ^ 2)) = q11EdgeS001G034082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01AtanDown ^ 2) 4 q11EdgeS001G034082P01AtanP4 q11EdgeS001G034082P01AtanP5 q11EdgeS001G034082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_baaef185efd774e0 : q11EdgeS001G034082P01AtanP6 = N3.frac (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanP6_exact : (q11EdgeS001G034082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P01AtanP6 = N3.frac (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_baaef185efd774e0
  have hBridge2 : q11EdgeS001G034082P01AtanP5 = N3.frac (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9fa8abecc369c3d
  have hBridge3 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70962131277 : Int) * (70962131277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5035624075374181650729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P01AtanDown ^ 2) = (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanDown) := pow_two q11EdgeS001G034082P01AtanDown
  have hBridge10 : (q11EdgeS001G034082P01AtanDown ^ 2) = N3.frac (5035624075374181650729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3237922921701895655131296209326643240322936614697800799508315501972131191796194400610263901923149895000344649 : Int) * (5035624075374181650729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P01AtanP5 * (q11EdgeS001G034082P01AtanDown ^ 2)) = N3.frac (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P01AtanP5 * (q11EdgeS001G034082P01AtanDown ^ 2)) = q11EdgeS001G034082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P01AtanDown ^ 2) 5 q11EdgeS001G034082P01AtanP5 q11EdgeS001G034082P01AtanP6 q11EdgeS001G034082P01AtanP5_exact hBridge19
def q11EdgeS001G034082P01AtanSeries : QI := ⟨((1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Rat) / (5005 * 2 ^ 520)), ((1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082P01AtanShifted : QI := ⟨((1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Rat) / (5005 * 2 ^ 520)), ((1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G034082P01AtanPositive : QI := ⟨((493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G034082P01AtanValue : QI := ⟨((828122488623 : Rat) / 549755813888), ((51757655539 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5f022335c9145fab : q11EdgeS001G034082P01AtanSeries.lo = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39db7a9ed55cdb1f : q11EdgeS001G034082P01AtanSeries.hi = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanSeries_exact : atser q11EdgeS001G034082P01AtanRatio = q11EdgeS001G034082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P01AtanRatio q11EdgeS001G034082P01AtanDown q11EdgeS001G034082P01AtanUp q11EdgeS001G034082P01AtanH0 q11EdgeS001G034082P01AtanP6 q11EdgeS001G034082P01AtanSeries
    q11EdgeS001G034082P01AtanDown_exact q11EdgeS001G034082P01AtanUp_exact q11EdgeS001G034082P01AtanH0_exact q11EdgeS001G034082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01AtanDown = N3.frac (70962131277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P01AtanUp = N3.frac (35481065639) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082P01AtanH0 = N3.frac (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbf0bc14e5d292fb
  have hBridge7 : q11EdgeS001G034082P01AtanP6 = N3.frac (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_baaef185efd774e0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70962131277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70962131277 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (70962131277 : Int) * (992789285757639145304076407027606004837946039049538031872979562327354791342555158812616783565738395847174016473372153421317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (70450443626332655434661948078731462678343823934075486123974585891011754351405342256274495639285424205546554186446795325959681644231809 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanH0) = N3.frac (70450443626332655434661948078731462678343823934075486123974585891011754351405342256274495639285424205546554186446795325959681644231809) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70962131277 : Int) * (16304962618727977077892734411927025554741494084895750433086779851072611274557431321393689719988187682899382433212356659786742099121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) = N3.frac (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) / (13 : Rat)) = N3.frac (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((70450443626332655434661948078731462678343823934075486123974585891011754351405342256274495639285424205546554186446795325959681644231809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanH0) - ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) / (13 : Rat))) = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((70450443626332655434661948078731462678343823934075486123974585891011754351405342256274495639285424205546554186446795325959681644231809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1157034897816752408154071073863660981959699653051491225092133676125013150524334731504650588509207145243220424207842938110332019661966948307517 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1107201683941320080458329737634409623524827811742931472949881749115782122313649346552970077336078420800060382766381049296753691544078710944349808932181601775037 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanH0) + ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) / (13 : Rat))) = N3.frac (1107201683941320080458329737634409623524827811742931472949881749115782122313649346552970077336078420800060382766381049296753691544078710944349808932181601775037) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35481065639 : Int) * 1099511627776 - (70962131277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082P01AtanUp - q11EdgeS001G034082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1107201683941320080458329737634409623524827811742931472949881749115782122313649346552970077336078420800060382766381049296753691544078710944349808932181601775037 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanH0) + ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P01AtanUp - q11EdgeS001G034082P01AtanDown)) = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P01AtanSeries.lo = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f022335c9145fab
  have hBridge52 : q11EdgeS001G034082P01AtanSeries.hi = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39db7a9ed55cdb1f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanH0) - ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) / (13 : Rat))) = q11EdgeS001G034082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanH0) + ((q11EdgeS001G034082P01AtanDown * q11EdgeS001G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P01AtanUp - q11EdgeS001G034082P01AtanDown)) = q11EdgeS001G034082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c21f752775a47b8 : q11EdgeS001G034082P01AtanShifted.lo = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e54e8a9263fff9a9 : q11EdgeS001G034082P01AtanShifted.hi = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanShifted_exact : atanS q11EdgeS001G034082P01AtanReduced = q11EdgeS001G034082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P01AtanReduced q11EdgeS001G034082P01AtanRatio q11EdgeS001G034082P01AtanIndex q11EdgeS001G034082P01AtanSeries q11EdgeS001G034082P01AtanShifted
    q11EdgeS001G034082P01AtanIndex_exact q11EdgeS001G034082P01AtanRatio_exact q11EdgeS001G034082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01AtanSeries.lo = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f022335c9145fab
  have hBridge5 : q11EdgeS001G034082P01AtanSeries.hi = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39db7a9ed55cdb1f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P01AtanSeries.lo) = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P01AtanSeries.hi) = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P01AtanShifted.lo = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c21f752775a47b8
  have hBridge17 : q11EdgeS001G034082P01AtanShifted.hi = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e54e8a9263fff9a9
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P01AtanSeries.lo) = q11EdgeS001G034082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P01AtanSeries.hi) = q11EdgeS001G034082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7a64e1fc52721eaf : q11EdgeS001G034082P01AtanPositive.lo = N3.frac (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7da1883e3eaa141e : q11EdgeS001G034082P01AtanPositive.hi = N3.frac (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P01AtanPositive_exact : atanP q11EdgeS001G034082P01AtanMagnitude = q11EdgeS001G034082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P01AtanMagnitude q11EdgeS001G034082P01AtanReduced q11EdgeS001G034082P01AtanShifted q11EdgeS001G034082P01AtanPositive
    q11EdgeS001G034082P01AtanReduced_exact q11EdgeS001G034082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01AtanMagnitude = N3.frac (28995449229627141361) (1871357085000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1871357085000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871357084999999999 rfl
  have hInt7 : (1 : Int) * 1871357085000000000 < (28995449229627141361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27124092144627141360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P01AtanShifted.lo = N3.frac (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c21f752775a47b8
  have hBridge24 : q11EdgeS001G034082P01AtanShifted.hi = N3.frac (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e54e8a9263fff9a9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1107201683956944431952661278752474517659942609103203206653919929725832202896574332105763004264780552845893160082035983087016331691670428062624646800139584105917 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P01AtanShifted.hi) = N3.frac (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1107201683941319189541458418735055344890100936723975363981148899467538801370718730292844173598335162219107230676879212017027051505016365988694669217631404986947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P01AtanShifted.lo) = N3.frac (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P01AtanPositive.lo = N3.frac (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a64e1fc52721eaf
  have hBridge46 : q11EdgeS001G034082P01AtanPositive.hi = N3.frac (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7da1883e3eaa141e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P01AtanShifted.hi) = q11EdgeS001G034082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P01AtanShifted.lo) = q11EdgeS001G034082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P01AtanValue_exact : atanI q11EdgeS001G034082P01AtanArgument = q11EdgeS001G034082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P01AtanArgument q11EdgeS001G034082P01AtanMagnitude q11EdgeS001G034082P01AtanPositive q11EdgeS001G034082P01AtanValue
    q11EdgeS001G034082P01AtanMagnitude_exact q11EdgeS001G034082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01AtanArgument = N3.frac (28995449229627141361) (1871357085000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1871357085000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871357084999999999 rfl
  have hInt7 : (0 : Int) * 1871357085000000000 ≤ (28995449229627141361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28995449229627141361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P01AtanPositive.lo = N3.frac (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a64e1fc52721eaf
  have hBridge10 : q11EdgeS001G034082P01AtanPositive.hi = N3.frac (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7da1883e3eaa141e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1656244977246 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 222754003097556692697733999111461320531511411523146548806978156045727233249276179018380174707785096212635118067146551378071450861820809412134722520372115448901416527748661248 rfl
  have hInt13 : (493578981117692397225399873543958896774276915531340724868249073117994037680296597400040836045520667646433296106628681215625038386607713835339801845256434927513833431520562423 : Int) * 1099511627776 < ((1656244977246 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104912396752847108490586289540981354605374457285764236620299309900695759770831743925435161534037909918168639014022211729951196518422318432503463091324422151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P01AtanPositive.lo) = N3.frac (1656244977246) 1099511627776 := root129_rdn_cert (1656244977246 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1656244977248 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 222772688779906977757016072262548293006516966174533606030193345960358042034611539073401420179159635036662587818507710107729965753574274767238383061216321727319828135344603135 rfl
  have hInt17 : (493578981117990425074541922203089058571391339400049025941396939165878721488831292564644602291338015401464299236758175333154768235144013851936013592566208060308687262411076361 : Int) * 1099511627776 ≤ (1656244977248 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104893711070496823431304216389894382130368902634377179397084119986064950985496383870413916062663371094141169262661053000292681626668853077399802550480215872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G034082P01AtanPositive.hi) = N3.frac (1656244977248) 1099511627776 := root129_rup_cert (1656244977248 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P01AtanValue.lo = N3.frac (828122488623) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G034082P01AtanValue.hi = N3.frac (51757655539) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656244977246 : Int) * 549755813888 = (828122488623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P01AtanPositive.lo) = q11EdgeS001G034082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656244977248 : Int) * 34359738368 = (51757655539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P01AtanPositive.hi) = q11EdgeS001G034082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P01 : EV := ⟨⟨((-436179818413 : Rat) / 1099511627776), ((-436179818409 : Rat) / 1099511627776)⟩, ⟨((777014278851 : Rat) / 1099511627776), ((194253569713 : Rat) / 274877906944)⟩, ⟨((828122488623 : Rat) / 549755813888), ((51757655539 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G034082P01AtU_exact : edge q11EdgeS001G034082P01U q11EdgeS001G034082Y = q11EdgeS001G034082P01 := by
  refine q11Edge082_exact q11EdgeS001G034082P01U q11EdgeS001G034082Y q11EdgeS001G034082P01LogArgument q11EdgeS001G034082P01AtanArgument q11EdgeS001G034082P01LogValue q11EdgeS001G034082P01AtanValue q11EdgeS001G034082P01
    q11EdgeS001G034082P01LogArgument_exact q11EdgeS001G034082P01AtanArgument_exact q11EdgeS001G034082P01LogValue_exact q11EdgeS001G034082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P01U = N3.frac (202968144607389989527) (100327218950133302500) := rfl
  have hBridge5 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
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
  have hInt17 : 0 < (100327218950133302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100327218950133302499 rfl
  have hInt18 : (0 : Int) * 100327218950133302500 ≤ (202968144607389989527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202968144607389989527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P01LogValue.lo = N3.frac (777014278851) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082P01LogValue.hi = N3.frac (194253569713) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (777014278851 : Int) * (1099511627776 : Int) = (777014278851 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) = N3.frac (777014278851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194253569713 : Int) * (274877906944 : Int) = (194253569713 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) = N3.frac (194253569713) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P01AtanValue.lo = N3.frac (828122488623) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G034082P01AtanValue.hi = N3.frac (51757655539) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((777014278851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322497348925 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) - (1 : Rat)) = N3.frac (-322497348925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4412437752724008848158464409600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202968144607389989527 : Int) * (-322497348925 : Int) * (4412437752724008848158464409600 : Int) = (-2618267542084372263441640588339 : Int) * 100327218950133302500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2618267542084372263441640588339) (4412437752724008848158464409600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (828122488623 : Int) * (172360849715781595631190016 : Int) = (33899969388523064399015625 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.lo) = N3.frac (33899969388523064399015625) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4412437752724008848158464409600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4412437752724008848158464409600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2618267542084372263441640588339 : Int) * 172360849715781595631190016 + (33899969388523064399015625 : Int) * 4412437752724008848158464409600) * (4412437752724008848158464409600 : Int) = (-1750428325738181814826840588339 : Int) * 4412437752724008848158464409600 * 172360849715781595631190016 := rfl
  have hBridge57 : ((q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.lo)) = N3.frac (-1750428325738181814826840588339) (4412437752724008848158464409600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194253569713 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80624337231 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80624337231) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27577735954525055300990402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202968144607389989527 : Int) * (-80624337231 : Int) * (27577735954525055300990402560000 : Int) = (-16364172137976584610358406179737 : Int) * 100327218950133302500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) - (1 : Rat))) = N3.frac (-16364172137976584610358406179737) (27577735954525055300990402560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10772553107236349726949376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (51757655539 : Int) * (10772553107236349726949376 : Int) = (2118748086785250020953125 : Int) * 40130887580053321 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.hi) = N3.frac (2118748086785250020953125) (10772553107236349726949376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27577735954525055300990402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10772553107236349726949376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27577735954525055300990402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16364172137976584610358406179737 : Int) * 10772553107236349726949376 + (2118748086785250020953125 : Int) * 27577735954525055300990402560000) * (27577735954525055300990402560000 : Int) = (-10940177035806344556718406179737 : Int) * 27577735954525055300990402560000 * 10772553107236349726949376 := rfl
  have hBridge77 : ((q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.hi)) = N3.frac (-10940177035806344556718406179737) (27577735954525055300990402560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4412437752724008848158464409600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-436179818413 : Int) * 4412437752724008848158464409600 ≤ (-1750428325738181814826840588339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4217331480262988768371839860736 rfl
  have hInt80 : (-1750428325738181814826840588339 : Int) * 1099511627776 < ((-436179818413 : Int)+1) * 4412437752724008848158464409600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195106272461020079786624548863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.lo))) = N3.frac (-436179818413) 1099511627776 := root129_rdn_cert (-436179818413 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27577735954525055300990402560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-436179818409 : Int)-1) * 27577735954525055300990402560000 < (-10940177035806344556718406179737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6618098715429746230632632025087 rfl
  have hInt84 : (-10940177035806344556718406179737 : Int) * 1099511627776 ≤ (-436179818409 : Int) * 27577735954525055300990402560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20959637239095309070357770534912 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.hi))) = N3.frac (-436179818409) 1099511627776 := root129_rup_cert (-436179818409 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P01.g.lo = N3.frac (-436179818413) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-436179818413 : Int) * 1099511627776 = (-436179818413 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.lo))) = q11EdgeS001G034082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P01.g.hi = N3.frac (-436179818409) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-436179818409 : Int) * 1099511627776 = (-436179818409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P01AtanValue.hi))) = q11EdgeS001G034082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P01.l.lo = N3.frac (777014278851) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (777014278851 : Int) * 1099511627776 = (777014278851 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.lo) = q11EdgeS001G034082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P01.l.hi = N3.frac (194253569713) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194253569713 : Int) * 274877906944 = (194253569713 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P01LogValue.hi) = q11EdgeS001G034082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P01.a.lo = N3.frac (828122488623) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (828122488623 : Int) * 549755813888 = (828122488623 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G034082P01AtanValue.lo = q11EdgeS001G034082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P01.a.hi = N3.frac (51757655539) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (51757655539 : Int) * 34359738368 = (51757655539 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G034082P01AtanValue.hi = q11EdgeS001G034082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P01_exact : edge (q11EdgeS001G034082X - pinnedEdge 1) q11EdgeS001G034082Y = q11EdgeS001G034082P01 := by
  rw [q11EdgeS001G034082P01U_exact]
  exact q11EdgeS001G034082P01AtU_exact

end Li2Lean.P0.Q11Data
end
