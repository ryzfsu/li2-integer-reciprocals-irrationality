/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G026.Coordinates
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
def q11EdgeS002G026082P02U : Rat := ((9510211321464660800429 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082P02LogArgument : Rat := ((91322787551070656424448004572873318966584041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082P02AtanArgument : Rat := ((9510211321464660800429 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082P02U_exact : q11EdgeS002G026082X - pinnedEdge 2 = q11EdgeS002G026082P02U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (16 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (9510211321464660800429 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 2) = N3.frac (9510211321464660800429) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P02U = N3.frac (9510211321464660800429) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9510211321464660800429 : Int) * 5033510732905781605000 = (9510211321464660800429 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 2) = q11EdgeS002G026082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P02LogArgument_exact : q11EdgeS002G026082P02U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P02LogArgument := by
  have hBridge1 : q11EdgeS002G026082P02U = N3.frac (9510211321464660800429) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9510211321464660800429 : Int) * (9510211321464660800429 : Int) * (25336230298277698684051810035956376025000000 : Int) = (90444119378914609850545504572873318966584041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082P02U * q11EdgeS002G026082P02U) = N3.frac (90444119378914609850545504572873318966584041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02U ^ 2) = (q11EdgeS002G026082P02U * q11EdgeS002G026082P02U) := pow_two q11EdgeS002G026082P02U
  have hBridge8 : (q11EdgeS002G026082P02U ^ 2) = N3.frac (90444119378914609850545504572873318966584041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187474603310000000 : Int) * (187474603310000000 : Int) * (1013449211931107947362072401438255041 : Int) = (35146726886241862956100000000000000 : Int) * 1006702146581156321 * 1006702146581156321 := rfl
  have hBridge14 : (q11EdgeS002G026082Y * q11EdgeS002G026082Y) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G026082Y ^ 2) = (q11EdgeS002G026082Y * q11EdgeS002G026082Y) := pow_two q11EdgeS002G026082Y
  have hBridge16 : (q11EdgeS002G026082Y ^ 2) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := hBridge15.trans hBridge14
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90444119378914609850545504572873318966584041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (91322787551070656424448004572873318966584041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P02U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (91322787551070656424448004572873318966584041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P02LogArgument = N3.frac (91322787551070656424448004572873318966584041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91322787551070656424448004572873318966584041 : Int) * 25336230298277698684051810035956376025000000 = (91322787551070656424448004572873318966584041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P02U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P02AtanArgument_exact : q11EdgeS002G026082P02U / q11EdgeS002G026082Y = q11EdgeS002G026082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P02U = N3.frac (9510211321464660800429) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9510211321464660800429 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (9510211321464660800429 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P02U / q11EdgeS002G026082Y) = N3.frac (9510211321464660800429) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P02AtanArgument = N3.frac (9510211321464660800429) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9510211321464660800429 : Int) * 937373016550000000000 = (9510211321464660800429 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P02U / q11EdgeS002G026082Y) = q11EdgeS002G026082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P02LogK : Int := 2
def q11EdgeS002G026082P02LogDown : Rat := ((247694866233 : Rat) / 274877906944)
def q11EdgeS002G026082P02LogUp : Rat := ((990779464933 : Rat) / 1099511627776)
def q11EdgeS002G026082P02LogY : Rat := ((-27183040711 : Rat) / 522572773177)
theorem q11EdgeS002G026082P02LogK_exact : logRed q11EdgeS002G026082P02LogArgument = q11EdgeS002G026082P02LogK := by
  have hBridge1 : q11EdgeS002G026082P02LogArgument = N3.frac (91322787551070656424448004572873318966584041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1266154959915199400563830888615577821966439 : Int) * 91322787551070656424448004572873318966584041 + (4563772867936487372073407841165142639796367 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P02LogArgument.num = (91322787551070656424448004572873318966584041 : Int) ∧ q11EdgeS002G026082P02LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-1266154959915199400563830888615577821966439) (4563772867936487372073407841165142639796367) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91322787551070656424448004572873318966584041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91322787551070656424448004572873318966584041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91322787551070656424448004572873318966584041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91322787551070656424448004572873318966584041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (91322787551070656424448004572873318966584041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P02LogArgument / pow2z (2 : Int)) = N3.frac (91322787551070656424448004572873318966584041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101344921193110794736207240143825504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101344921193110794736207240143825504099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91322787551070656424448004572873318966584041 : Int) * 3 ≤ (4 : Int) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131411322119231209671484946856682059500247877 rfl
  have hBridge42 : (q11EdgeS002G026082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101344921193110794736207240143825504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101344921193110794736207240143825504099999999 rfl
  have hInt45 : (2 : Int) * 101344921193110794736207240143825504100000000 ≤ (91322787551070656424448004572873318966584041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71278520266990379800929533430968948699752123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91322787551070656424448004572873318966584041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G026082P02LogDown_exact : rdn (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK) = q11EdgeS002G026082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogArgument = N3.frac (91322787551070656424448004572873318966584041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91322787551070656424448004572873318966584041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (91322787551070656424448004572873318966584041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK) = N3.frac (91322787551070656424448004572873318966584041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101344921193110794736207240143825504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990779464932 : Int) * 101344921193110794736207240143825504100000000 ≤ (91322787551070656424448004572873318966584041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33505923500965993431170874615300849013922816 rfl
  have hInt18 : (91322787551070656424448004572873318966584041 : Int) * 1099511627776 < ((990779464932 : Int)+1) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67838997692144801305036365528524655086077183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK)) = N3.frac (990779464932) 1099511627776 := root129_rdn_cert (990779464932 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P02LogDown = N3.frac (247694866233) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990779464932 : Int) * 274877906944 = (247694866233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK)) = q11EdgeS002G026082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P02LogUp_exact : rup (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK) = q11EdgeS002G026082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogArgument = N3.frac (91322787551070656424448004572873318966584041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91322787551070656424448004572873318966584041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (91322787551070656424448004572873318966584041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK) = N3.frac (91322787551070656424448004572873318966584041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101344921193110794736207240143825504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990779464933 : Int)-1) * 101344921193110794736207240143825504100000000 < (91322787551070656424448004572873318966584041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33505923500965993431170874615300849013922815 rfl
  have hInt18 : (91322787551070656424448004572873318966584041 : Int) * 1099511627776 ≤ (990779464933 : Int) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67838997692144801305036365528524655086077184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK)) = N3.frac (990779464933) 1099511627776 := root129_rup_cert (990779464933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P02LogUp = N3.frac (990779464933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990779464933 : Int) * 1099511627776 = (990779464933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P02LogArgument / pow2z q11EdgeS002G026082P02LogK)) = q11EdgeS002G026082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P02LogY_exact : logCoordinate q11EdgeS002G026082P02LogDown = q11EdgeS002G026082P02LogY := by
  have hBridge1 : q11EdgeS002G026082P02LogDown = N3.frac (247694866233) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((247694866233 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-27183040711 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P02LogDown - (1 : Rat)) = N3.frac (-27183040711) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((247694866233 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (522572773177 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P02LogDown + (1 : Rat)) = N3.frac (522572773177) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27183040711 : Int) * 274877906944 * (522572773177 : Int) = (-27183040711 : Int) * 274877906944 * (522572773177 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P02LogDown - (1 : Rat)) / (q11EdgeS002G026082P02LogDown + (1 : Rat))) = N3.frac (-27183040711) (522572773177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P02LogDown = ((q11EdgeS002G026082P02LogDown - (1 : Rat)) / (q11EdgeS002G026082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P02LogDown = N3.frac (-27183040711) (522572773177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt23 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27183040711 : Int) * 522572773177 = (-27183040711 : Int) * 522572773177 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P02LogDown = q11EdgeS002G026082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P02LogH0 : Rat := ((752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396 : Rat) / 751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255)
def q11EdgeS002G026082P02LogH1 : Rat := ((919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221 : Rat) / 2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095)
def q11EdgeS002G026082P02LogH2 : Rat := ((2020022483720701574802757263134231414427734552676433538696407776930783136 : Rat) / 10080588121874395629305233779257907901294126385433660664900943452759193055)
def q11EdgeS002G026082P02LogH3 : Rat := ((1056913194443630657759373927567937989283243605305 : Rat) / 7382820491343904519597130084779950465235002281859)
def q11EdgeS002G026082P02LogH4 : Rat := ((3010555595245566147876308 : Rat) / 27035148023324128776659571)
def q11EdgeS002G026082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P02LogP1 : Rat := ((738917702295883385521 : Rat) / 273082303265900290673329)
def q11EdgeS002G026082P02LogP2 : Rat := ((545999370766227746665861763311368712441441 : Rat) / 74573944357009136561587172573534853184191942241)
def q11EdgeS002G026082P02LogP3 : Rat := ((403448600501579128089623917529326777955478955594070276539775761 : Rat) / 20364824488635142685465118745975571517765911889764971040203926167190289)
def q11EdgeS002G026082P02LogP4 : Rat := ((298115312877116634499265206310836894204158873042320197559518352128406775382854156481 : Rat) / 5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081)
def q11EdgeS002G026082P02LogP5 : Rat := ((220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601 : Rat) / 1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649)
def q11EdgeS002G026082P02LogP6 : Rat := ((162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121 : Rat) / 414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521)
theorem q11EdgeS002G026082P02LogH6_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 6 0 = q11EdgeS002G026082P02LogH6 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P02LogH5_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 5 1 = q11EdgeS002G026082P02LogH5 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (738917702295883385521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 273082303265900290673329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH6)) = q11EdgeS002G026082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 5 0 q11EdgeS002G026082P02LogH6 q11EdgeS002G026082P02LogH5 q11EdgeS002G026082P02LogH6_exact hBridge32
theorem q11EdgeS002G026082P02LogH4_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 4 2 = q11EdgeS002G026082P02LogH4 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH4 = N3.frac (3010555595245566147876308) (27035148023324128776659571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3003905335924903197406619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (738917702295883385521 : Int) * (1 : Int) * (3003905335924903197406619 : Int) = (738917702295883385521 : Int) * 273082303265900290673329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH5) = N3.frac (738917702295883385521) (3003905335924903197406619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3003905335924903197406619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27035148023324128776659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3003905335924903197406619 + (738917702295883385521 : Int) * 9) * (27035148023324128776659571 : Int) = (3010555595245566147876308 : Int) * 9 * 3003905335924903197406619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH5)) = N3.frac (3010555595245566147876308) (27035148023324128776659571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27035148023324128776659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27035148023324128776659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3010555595245566147876308 : Int) * 27035148023324128776659571 = (3010555595245566147876308 : Int) * 27035148023324128776659571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH5)) = q11EdgeS002G026082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 4 1 q11EdgeS002G026082P02LogH5 q11EdgeS002G026082P02LogH4 q11EdgeS002G026082P02LogH5_exact hBridge32
theorem q11EdgeS002G026082P02LogH3_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 3 3 = q11EdgeS002G026082P02LogH3 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH3 = N3.frac (1056913194443630657759373927567937989283243605305) (7382820491343904519597130084779950465235002281859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P02LogH4 = N3.frac (3010555595245566147876308) (27035148023324128776659571) := rfl
  have hInt19 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27035148023324128776659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7382820491343904519597130084779950465235002281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (738917702295883385521 : Int) * (3010555595245566147876308 : Int) * (7382820491343904519597130084779950465235002281859 : Int) = (2224552823072869245498201170802208535386136468 : Int) * 273082303265900290673329 * 27035148023324128776659571 := rfl
  have hBridge23 : ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH4) = N3.frac (2224552823072869245498201170802208535386136468) (7382820491343904519597130084779950465235002281859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7382820491343904519597130084779950465235002281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7382820491343904519597130084779950465235002281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7382820491343904519597130084779950465235002281859 + (2224552823072869245498201170802208535386136468 : Int) * 7) * (7382820491343904519597130084779950465235002281859 : Int) = (1056913194443630657759373927567937989283243605305 : Int) * 7 * 7382820491343904519597130084779950465235002281859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH4)) = N3.frac (1056913194443630657759373927567937989283243605305) (7382820491343904519597130084779950465235002281859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7382820491343904519597130084779950465235002281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7382820491343904519597130084779950465235002281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1056913194443630657759373927567937989283243605305 : Int) * 7382820491343904519597130084779950465235002281859 = (1056913194443630657759373927567937989283243605305 : Int) * 7382820491343904519597130084779950465235002281859 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH4)) = q11EdgeS002G026082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 3 2 q11EdgeS002G026082P02LogH4 q11EdgeS002G026082P02LogH3 q11EdgeS002G026082P02LogH4_exact hBridge32
theorem q11EdgeS002G026082P02LogH2_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 2 4 = q11EdgeS002G026082P02LogH2 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH2 = N3.frac (2020022483720701574802757263134231414427734552676433538696407776930783136) (10080588121874395629305233779257907901294126385433660664900943452759193055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P02LogH3 = N3.frac (1056913194443630657759373927567937989283243605305) (7382820491343904519597130084779950465235002281859) := rfl
  have hInt19 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7382820491343904519597130084779950465235002281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2016117624374879125861046755851581580258825277086732132980188690551838611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (738917702295883385521 : Int) * (1056913194443630657759373927567937989283243605305 : Int) * (2016117624374879125861046755851581580258825277086732132980188690551838611 : Int) = (780971869164489788342101456529966833781855117940281143243817275788905 : Int) * 273082303265900290673329 * 7382820491343904519597130084779950465235002281859 := rfl
  have hBridge23 : ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH3) = N3.frac (780971869164489788342101456529966833781855117940281143243817275788905) (2016117624374879125861046755851581580258825277086732132980188690551838611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2016117624374879125861046755851581580258825277086732132980188690551838611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10080588121874395629305233779257907901294126385433660664900943452759193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2016117624374879125861046755851581580258825277086732132980188690551838611 + (780971869164489788342101456529966833781855117940281143243817275788905 : Int) * 5) * (10080588121874395629305233779257907901294126385433660664900943452759193055 : Int) = (2020022483720701574802757263134231414427734552676433538696407776930783136 : Int) * 5 * 2016117624374879125861046755851581580258825277086732132980188690551838611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH3)) = N3.frac (2020022483720701574802757263134231414427734552676433538696407776930783136) (10080588121874395629305233779257907901294126385433660664900943452759193055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10080588121874395629305233779257907901294126385433660664900943452759193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10080588121874395629305233779257907901294126385433660664900943452759193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2020022483720701574802757263134231414427734552676433538696407776930783136 : Int) * 10080588121874395629305233779257907901294126385433660664900943452759193055 = (2020022483720701574802757263134231414427734552676433538696407776930783136 : Int) * 10080588121874395629305233779257907901294126385433660664900943452759193055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH3)) = q11EdgeS002G026082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 2 3 q11EdgeS002G026082P02LogH3 q11EdgeS002G026082P02LogH2 q11EdgeS002G026082P02LogH3_exact hBridge32
theorem q11EdgeS002G026082P02LogH1_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 1 5 = q11EdgeS002G026082P02LogH1 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH1 = N3.frac (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221) (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P02LogH2 = N3.frac (2020022483720701574802757263134231414427734552676433538696407776930783136) (10080588121874395629305233779257907901294126385433660664900943452759193055) := rfl
  have hInt19 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10080588121874395629305233779257907901294126385433660664900943452759193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (738917702295883385521 : Int) * (2020022483720701574802757263134231414427734552676433538696407776930783136 : Int) * (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) = (1492630372256924308792854790684911641106879895096818724213491377286066381952906948761533373856 : Int) * 273082303265900290673329 * 10080588121874395629305233779257907901294126385433660664900943452759193055 := rfl
  have hBridge23 : ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH2) = N3.frac (1492630372256924308792854790684911641106879895096818724213491377286066381952906948761533373856) (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 + (1492630372256924308792854790684911641106879895096818724213491377286066381952906948761533373856 : Int) * 3) * (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) = (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221 : Int) * 3 * 2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH2)) = N3.frac (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221) (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221 : Int) * 2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 = (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221 : Int) * 2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH2)) = q11EdgeS002G026082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 1 4 q11EdgeS002G026082P02LogH2 q11EdgeS002G026082P02LogH1 q11EdgeS002G026082P02LogH2_exact hBridge32
theorem q11EdgeS002G026082P02LogH0_exact : hsum (q11EdgeS002G026082P02LogY ^ 2) 0 6 = q11EdgeS002G026082P02LogH0 := by
  have hBridge1 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt2 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge6 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge8 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P02LogH0 = N3.frac (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396) (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P02LogH1 = N3.frac (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221) (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095) := rfl
  have hInt19 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (738917702295883385521 : Int) * (919102704571035573291565185228585650225851601497975871572745450206841776742074157813221750217221 : Int) * (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) = (679141258635561721446841410114744286013553428827248198800541049807509576987800158024554900304347827576726366636257141 : Int) * 273082303265900290673329 * 2752830222596335946948316991313702215754234164808637158545595876488667131080363752593380650530095 := rfl
  have hBridge23 : ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH1) = N3.frac (679141258635561721446841410114744286013553428827248198800541049807509576987800158024554900304347827576726366636257141) (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 + (679141258635561721446841410114744286013553428827248198800541049807509576987800158024554900304347827576726366636257141 : Int) * 1) * (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) = (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396 : Int) * 1 * 751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH1)) = N3.frac (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396) (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396 : Int) * 751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 = (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396 : Int) * 751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P02LogY ^ 2) * q11EdgeS002G026082P02LogH1)) = q11EdgeS002G026082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 0 5 q11EdgeS002G026082P02LogH1 q11EdgeS002G026082P02LogH0 q11EdgeS002G026082P02LogH1_exact hBridge32
theorem q11EdgeS002G026082P02LogP0_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P02LogP0 := by
  have hBridge1 : q11EdgeS002G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P02LogP1_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P02LogP1 := by
  have hBridge1 : q11EdgeS002G026082P02LogP1 = N3.frac (738917702295883385521) (273082303265900290673329) := rfl
  have hBridge2 : q11EdgeS002G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt4 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge8 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge10 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (738917702295883385521 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 1 * 273082303265900290673329 := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogP0 * (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (738917702295883385521 : Int) * 273082303265900290673329 = (738917702295883385521 : Int) * 273082303265900290673329 := rfl
  have hBridge19 : (q11EdgeS002G026082P02LogP0 * (q11EdgeS002G026082P02LogY ^ 2)) = q11EdgeS002G026082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 0 q11EdgeS002G026082P02LogP0 q11EdgeS002G026082P02LogP1 q11EdgeS002G026082P02LogP0_exact hBridge19
theorem q11EdgeS002G026082P02LogP2_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P02LogP2 := by
  have hBridge1 : q11EdgeS002G026082P02LogP2 = N3.frac (545999370766227746665861763311368712441441) (74573944357009136561587172573534853184191942241) := rfl
  have hBridge2 : q11EdgeS002G026082P02LogP1 = N3.frac (738917702295883385521) (273082303265900290673329) := rfl
  have hBridge3 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt4 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge8 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge10 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge9.trans hBridge8
  have hInt11 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74573944357009136561587172573534853184191942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (738917702295883385521 : Int) * (738917702295883385521 : Int) * (74573944357009136561587172573534853184191942241 : Int) = (545999370766227746665861763311368712441441 : Int) * 273082303265900290673329 * 273082303265900290673329 := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogP1 * (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (545999370766227746665861763311368712441441) (74573944357009136561587172573534853184191942241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74573944357009136561587172573534853184191942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74573944357009136561587172573534853184191942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (545999370766227746665861763311368712441441 : Int) * 74573944357009136561587172573534853184191942241 = (545999370766227746665861763311368712441441 : Int) * 74573944357009136561587172573534853184191942241 := rfl
  have hBridge19 : (q11EdgeS002G026082P02LogP1 * (q11EdgeS002G026082P02LogY ^ 2)) = q11EdgeS002G026082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 1 q11EdgeS002G026082P02LogP1 q11EdgeS002G026082P02LogP2 q11EdgeS002G026082P02LogP1_exact hBridge19
theorem q11EdgeS002G026082P02LogP3_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P02LogP3 := by
  have hBridge1 : q11EdgeS002G026082P02LogP3 = N3.frac (403448600501579128089623917529326777955478955594070276539775761) (20364824488635142685465118745975571517765911889764971040203926167190289) := rfl
  have hBridge2 : q11EdgeS002G026082P02LogP2 = N3.frac (545999370766227746665861763311368712441441) (74573944357009136561587172573534853184191942241) := rfl
  have hBridge3 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt4 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge8 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge10 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge9.trans hBridge8
  have hInt11 : (74573944357009136561587172573534853184191942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20364824488635142685465118745975571517765911889764971040203926167190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (545999370766227746665861763311368712441441 : Int) * (738917702295883385521 : Int) * (20364824488635142685465118745975571517765911889764971040203926167190289 : Int) = (403448600501579128089623917529326777955478955594070276539775761 : Int) * 74573944357009136561587172573534853184191942241 * 273082303265900290673329 := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogP2 * (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (403448600501579128089623917529326777955478955594070276539775761) (20364824488635142685465118745975571517765911889764971040203926167190289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20364824488635142685465118745975571517765911889764971040203926167190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20364824488635142685465118745975571517765911889764971040203926167190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (403448600501579128089623917529326777955478955594070276539775761 : Int) * 20364824488635142685465118745975571517765911889764971040203926167190289 = (403448600501579128089623917529326777955478955594070276539775761 : Int) * 20364824488635142685465118745975571517765911889764971040203926167190289 := rfl
  have hBridge19 : (q11EdgeS002G026082P02LogP2 * (q11EdgeS002G026082P02LogY ^ 2)) = q11EdgeS002G026082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 2 q11EdgeS002G026082P02LogP2 q11EdgeS002G026082P02LogP3 q11EdgeS002G026082P02LogP2_exact hBridge19
theorem q11EdgeS002G026082P02LogP4_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P02LogP4 := by
  have hBridge1 : q11EdgeS002G026082P02LogP4 = N3.frac (298115312877116634499265206310836894204158873042320197559518352128406775382854156481) (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081) := rfl
  have hBridge2 : q11EdgeS002G026082P02LogP3 = N3.frac (403448600501579128089623917529326777955478955594070276539775761) (20364824488635142685465118745975571517765911889764971040203926167190289) := rfl
  have hBridge3 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt4 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge8 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge10 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge9.trans hBridge8
  have hInt11 : (20364824488635142685465118745975571517765911889764971040203926167190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (403448600501579128089623917529326777955478955594070276539775761 : Int) * (738917702295883385521 : Int) * (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 : Int) = (298115312877116634499265206310836894204158873042320197559518352128406775382854156481 : Int) * 20364824488635142685465118745975571517765911889764971040203926167190289 * 273082303265900290673329 := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogP3 * (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (298115312877116634499265206310836894204158873042320197559518352128406775382854156481) (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298115312877116634499265206310836894204158873042320197559518352128406775382854156481 : Int) * 5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 = (298115312877116634499265206310836894204158873042320197559518352128406775382854156481 : Int) * 5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 := rfl
  have hBridge19 : (q11EdgeS002G026082P02LogP3 * (q11EdgeS002G026082P02LogY ^ 2)) = q11EdgeS002G026082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 3 q11EdgeS002G026082P02LogP3 q11EdgeS002G026082P02LogP4 q11EdgeS002G026082P02LogP3_exact hBridge19
theorem q11EdgeS002G026082P02LogP5_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P02LogP5 := by
  have hBridge1 : q11EdgeS002G026082P02LogP5 = N3.frac (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601) (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649) := rfl
  have hBridge2 : q11EdgeS002G026082P02LogP4 = N3.frac (298115312877116634499265206310836894204158873042320197559518352128406775382854156481) (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081) := rfl
  have hBridge3 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt4 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge8 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge10 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge9.trans hBridge8
  have hInt11 : (5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298115312877116634499265206310836894204158873042320197559518352128406775382854156481 : Int) * (738917702295883385521 : Int) * (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 : Int) = (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601 : Int) * 5561273176962294842319832305684246900513604373350782138475951265633670971879522732511880102081 * 273082303265900290673329 := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogP4 * (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601) (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601 : Int) * 1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 = (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601 : Int) * 1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 := rfl
  have hBridge19 : (q11EdgeS002G026082P02LogP4 * (q11EdgeS002G026082P02LogY ^ 2)) = q11EdgeS002G026082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 4 q11EdgeS002G026082P02LogP4 q11EdgeS002G026082P02LogP5 q11EdgeS002G026082P02LogP4_exact hBridge19
theorem q11EdgeS002G026082P02LogP6_exact : (q11EdgeS002G026082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P02LogP6 := by
  have hBridge1 : q11EdgeS002G026082P02LogP6 = N3.frac (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121) (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521) := rfl
  have hBridge2 : q11EdgeS002G026082P02LogP5 = N3.frac (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601) (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649) := rfl
  have hBridge3 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hInt4 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge8 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge10 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge9.trans hBridge8
  have hInt11 : (1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220282682010377399999904403800187631392245148239300419442779030144376995313012776324202415417384983711601 : Int) * (738917702295883385521 : Int) * (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 : Int) = (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121 : Int) * 1518685288255734173973783693219246841130047230937740246321443643186492009420842241260398174597323082091059220744097649 * 273082303265900290673329 := rfl
  have hBridge15 : (q11EdgeS002G026082P02LogP5 * (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121) (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121 : Int) * 414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 = (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121 : Int) * 414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 := rfl
  have hBridge19 : (q11EdgeS002G026082P02LogP5 * (q11EdgeS002G026082P02LogY ^ 2)) = q11EdgeS002G026082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02LogY ^ 2) 5 q11EdgeS002G026082P02LogP5 q11EdgeS002G026082P02LogP6 q11EdgeS002G026082P02LogP5_exact hBridge19
def q11EdgeS002G026082P02LogPositive : QI := ⟨((1409755268309 : Rat) / 1099511627776), ((1409755268311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P02LogPositive_exact : logPos q11EdgeS002G026082P02LogArgument q11EdgeS002G026082P02LogK = q11EdgeS002G026082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P02LogArgument q11EdgeS002G026082P02LogK q11EdgeS002G026082P02LogDown q11EdgeS002G026082P02LogUp q11EdgeS002G026082P02LogY q11EdgeS002G026082P02LogH0 q11EdgeS002G026082P02LogP6 q11EdgeS002G026082P02LogPositive
    q11EdgeS002G026082P02LogDown_exact q11EdgeS002G026082P02LogUp_exact q11EdgeS002G026082P02LogY_exact q11EdgeS002G026082P02LogH0_exact q11EdgeS002G026082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02LogDown = N3.frac (247694866233) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G026082P02LogUp = N3.frac (990779464933) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P02LogY = N3.frac (-27183040711) (522572773177) := rfl
  have hBridge7 : q11EdgeS002G026082P02LogH0 = N3.frac (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396) (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255) := rfl
  have hBridge8 : q11EdgeS002G026082P02LogP6 = N3.frac (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121) (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (247694866233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247694866232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (522572773177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522572773176 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27183040711 : Int) * 1 < (0 : Int) * 522572773177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27183040710 rfl
  have hBridge16 : q11EdgeS002G026082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082P02LogY) = N3.frac (27183040711) (522572773177) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27183040711) (522572773177))
  have hInt18 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27183040711 : Int) * (752428358945223977838469769553641930645386932743008670127915144427121054240304709581921651325979273462651040634964593396 : Int) * (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) = (-20453290713318944408596485527719436899050191497100623580713086948515876389939442097610408037606441722477445175566757832327029744556 : Int) * 522572773177 * 751749217686588416117022928143527186359373379314181421929114603377313544663316909423897096425674925635074314268328336255 := rfl
  have hBridge22 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0) = N3.frac (-20453290713318944408596485527719436899050191497100623580713086948515876389939442097610408037606441722477445175566757832327029744556) (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20453290713318944408596485527719436899050191497100623580713086948515876389939442097610408037606441722477445175566757832327029744556 : Int) * (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) = (-40906581426637888817192971055438873798100382994201247161426173897031752779878884195220816075212883444954890351133515664654059489112 : Int) * 1 * 392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) = N3.frac (-40906581426637888817192971055438873798100382994201247161426173897031752779878884195220816075212883444954890351133515664654059489112) (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216724555880815579817564713680848530691875765781450336033414629920905663965434081189803330981623618574852884700690010370121546482686410491225899688656217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27183040711 : Int) * (162770773246682794285540509842592051829937419949000725188525121817396569374179350172683425148196007577265156922117944163129121 : Int) * (216724555880815579817564713680848530691875765781450336033414629920905663965434081189803330981623618574852884700690010370121546482686410491225899688656217 : Int) = (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * 522572773177 * 414726076452913600773071670046642183353130989332936698792542783767698496681057371653873318422749210499005990965330966390126041701820735903521 := rfl
  have hBridge32 : ((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) = N3.frac (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031) (216724555880815579817564713680848530691875765781450336033414629920905663965434081189803330981623618574852884700690010370121546482686410491225899688656217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (522572773177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27183040711 : Int) * (-27183040711 : Int) * (273082303265900290673329 : Int) = (738917702295883385521 : Int) * 522572773177 * 522572773177 := rfl
  have hBridge37 : (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) = N3.frac (738917702295883385521) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082P02LogY ^ 2) = (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogY) := pow_two q11EdgeS002G026082P02LogY
  have hBridge39 : (q11EdgeS002G026082P02LogY ^ 2) = N3.frac (738917702295883385521) (273082303265900290673329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 273082303265900290673329 - (738917702295883385521 : Int) * 1) * (273082303265900290673329 : Int) = (272343385563604407287808 : Int) * 1 * 273082303265900290673329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2)) = N3.frac (272343385563604407287808) (273082303265900290673329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (216724555880815579817564713680848530691875765781450336033414629920905663965434081189803330981623618574852884700690010370121546482686410491225899688656217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (273082303265900290673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (216138133366623519146159397357155047460537217627919626349449664294331707823286859566312902363818021148060764147763871694506718210883948826110820177936384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (272343385563604407287808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * 273082303265900290673329 * (216138133366623519146159397357155047460537217627919626349449664294331707823286859566312902363818021148060764147763871694506718210883948826110820177936384 : Int) = (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * 216724555880815579817564713680848530691875765781450336033414629920905663965434081189803330981623618574852884700690010370121546482686410491225899688656217 * (272343385563604407287808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))) = N3.frac (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031) (216138133366623519146159397357155047460537217627919626349449664294331707823286859566312902363818021148060764147763871694506718210883948826110820177936384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (216138133366623519146159397357155047460537217627919626349449664294331707823286859566312902363818021148060764147763871694506718210883948826110820177936384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * (108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 : Int) = (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * 1 * 216138133366623519146159397357155047460537217627919626349449664294331707823286859566312902363818021148060764147763871694506718210883948826110820177936384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2)))) = N3.frac (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031) (108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G026082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G026082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990779464933 : Int) * 274877906944 - (247694866233 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G026082P02LogUp - q11EdgeS002G026082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990779464932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (247694866233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (990779464932 : Int) = (1 : Int) * 1099511627776 * (247694866233 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082P02LogUp - q11EdgeS002G026082P02LogDown) / q11EdgeS002G026082P02LogDown) = N3.frac (1) (990779464932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40906581426637888817192971055438873798100382994201247161426173897031752779878884195220816075212883444954890351133515664654059489112 : Int) * 108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 - (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * 392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135) * (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) = (-1856772812927304294869532136916963541857484898942390948132770784336287927271016766470098905313151788929442479235046213057870273435984477283421891624154531 : Int) * 392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 * 108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) = N3.frac (-1856772812927304294869532136916963541857484898942390948132770784336287927271016766470098905313151788929442479235046213057870273435984477283421891624154531) (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1856772812927304294869532136916963541857484898942390948132770784336287927271016766470098905313151788929442479235046213057870273435984477283421891624154531 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680) * (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 : Int) = (2180365649850448946787195006872507236886710162343796712506023758136057548882054548829582784381503076600557296793300250237899946789928546452880203549556756608338705381837 : Int) * 17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogK : Rat) * L2.lo)) = N3.frac (2180365649850448946787195006872507236886710162343796712506023758136057548882054548829582784381503076600557296793300250237899946789928546452880203549556756608338705381837) (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40906581426637888817192971055438873798100382994201247161426173897031752779878884195220816075212883444954890351133515664654059489112 : Int) * 108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 + (4424604555725528042767085837690875946658210935055990256568201536408525253330053067959578425918333282180463238655735532529963721292645031 : Int) * 392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135) * (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) = (-1856772812927302834750028747492709428719158460953328550923162215859503259764509751656765306395639362268561926185063093505001517043258742395393865051294301 : Int) * 392843673420120765050476713717255802058109833356201712021190539403131189122953366140842831113843120353034032305681958376745900632135 * 108069066683311759573079698678577523730268608813959813174724832147165853911643429783156451181909010574030382073881935847253359105441974413055410088968192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) = N3.frac (-1856772812927302834750028747492709428719158460953328550923162215859503259764509751656765306395639362268561926185063093505001517043258742395393865051294301) (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990779464932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1856772812927302834750028747492709428719158460953328550923162215859503259764509751656765306395639362268561926185063093505001517043258742395393865051294301 : Int) * 990779464932 + (1 : Int) * 17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680) * (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) = (-1856772812909305493632376233847244924456489999505799684514192655625794209890151908272438099670220336247121846667293779978303794523734935567478285833620061 : Int) * 17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 * 990779464932 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogUp - q11EdgeS002G026082P02LogDown) / q11EdgeS002G026082P02LogDown)) = N3.frac (-1856772812909305493632376233847244924456489999505799684514192655625794209890151908272438099670220336247121846667293779978303794523734935567478285833620061) (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1856772812909305493632376233847244924456489999505799684514192655625794209890151908272438099670220336247121846667293779978303794523734935567478285833620061 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680) * (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 : Int) = (2180365649852165446237193738016001985770921817006932417161629719899353719663049350618506576022144649983007616222486347055774521927699254589013131853783662579513735644723 : Int) * 17831396002746440329558150281965291415494320454303369173829597304282365895421165914220814445014986744715013042190519414796804252397925778154142664679751680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogUp - q11EdgeS002G026082P02LogDown) / q11EdgeS002G026082P02LogDown)) + ((q11EdgeS002G026082P02LogK : Rat) * L2.hi)) = N3.frac (2180365649852165446237193738016001985770921817006932417161629719899353719663049350618506576022144649983007616222486347055774521927699254589013131853783662579513735644723) (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1409755268309 : Int) * 1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 ≤ (2180365649850448946787195006872507236886710162343796712506023758136057548882054548829582784381503076600557296793300250237899946789928546452880203549556756608338705381837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031367513692643592799420278199557334997834325809733160568829094883051253980686593481380764329651187398580199537729278543714454022841242447126061221534849528091495104512 rfl
  have hInt115 : (2180365649850448946787195006872507236886710162343796712506023758136057548882054548829582784381503076600557296793300250237899946789928546452880203549556756608338705381837 : Int) * 1099511627776 < ((1409755268309 : Int)+1) * 1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 669166925656191430084772215426588162848227424058981093221987908775469053123535314536809089816828108781669304760530400754381654642427252936531648346465150471908504895487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogK : Rat) * L2.lo))) = N3.frac (1409755268309) 1099511627776 := root129_rdn_cert (1409755268309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1409755268311 : Int)-1) * 1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 < (2180365649852165446237193738016001985770921817006932417161629719899353719663049350618506576022144649983007616222486347055774521927699254589013131853783662579513735644723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218144178688522170633724963561328002326492142211111408789800037823814666410539599478868896898876798253895170288677521580309107969295748757497077276286509279938554626047 rfl
  have hInt119 : (2180365649852165446237193738016001985770921817006932417161629719899353719663049350618506576022144649983007616222486347055774521927699254589013131853783662579513735644723 : Int) * 1099511627776 ≤ (1409755268311 : Int) * 1700534439348835022884192493626145497846061749868714253790817003658520307104221908018189854146479296180249504298259679298096108665268495383657709568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482390260660312852250467530064817495519569607657602845001016965834705640693682308539320957247602497926354334009582157717787000695972746626160632291713490720061445373952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogUp - q11EdgeS002G026082P02LogDown) / q11EdgeS002G026082P02LogDown)) + ((q11EdgeS002G026082P02LogK : Rat) * L2.hi))) = N3.frac (1409755268311) 1099511627776 := root129_rup_cert (1409755268311 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082P02LogPositive.lo = N3.frac (1409755268309) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G026082P02LogPositive.hi = N3.frac (1409755268311) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1409755268309 : Int) * 1099511627776 = (1409755268309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogK : Rat) * L2.lo))) = q11EdgeS002G026082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1409755268311 : Int) * 1099511627776 = (1409755268311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082P02LogY * q11EdgeS002G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P02LogY) * q11EdgeS002G026082P02LogP6) / ((1 : Rat) - (q11EdgeS002G026082P02LogY ^ 2))))) + ((q11EdgeS002G026082P02LogUp - q11EdgeS002G026082P02LogDown) / q11EdgeS002G026082P02LogDown)) + ((q11EdgeS002G026082P02LogK : Rat) * L2.hi))) = q11EdgeS002G026082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082P02LogValue : QI := ⟨((1409755268309 : Rat) / 1099511627776), ((1409755268311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P02LogValue_exact : logI q11EdgeS002G026082P02LogArgument = q11EdgeS002G026082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P02LogArgument q11EdgeS002G026082P02LogK q11EdgeS002G026082P02LogPositive q11EdgeS002G026082P02LogValue q11EdgeS002G026082P02LogK_exact q11EdgeS002G026082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02LogArgument = N3.frac (91322787551070656424448004572873318966584041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (91322787551070656424448004572873318966584041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91322787551070656424448004572873318966584040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P02LogPositive.lo = N3.frac (1409755268309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082P02LogPositive.hi = N3.frac (1409755268311) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082P02LogValue.lo = N3.frac (1409755268309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082P02LogValue.hi = N3.frac (1409755268311) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1409755268309 : Int) * 1099511627776 = (1409755268309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082P02LogPositive.lo = q11EdgeS002G026082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1409755268311 : Int) * 1099511627776 = (1409755268311 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082P02LogPositive.hi = q11EdgeS002G026082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P02AtanMagnitude : Rat := ((9510211321464660800429 : Rat) / 937373016550000000000)
def q11EdgeS002G026082P02AtanReduced : Rat := ((937373016550000000000 : Rat) / 9510211321464660800429)
def q11EdgeS002G026082P02AtanRatio : Rat := ((937373016550000000000 : Rat) / 9510211321464660800429)
def q11EdgeS002G026082P02AtanDown : Rat := ((54186626165 : Rat) / 549755813888)
def q11EdgeS002G026082P02AtanUp : Rat := ((108373252331 : Rat) / 1099511627776)
def q11EdgeS002G026082P02AtanIndex : Nat := 0
theorem q11EdgeS002G026082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P02AtanArgument = q11EdgeS002G026082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P02AtanArgument = N3.frac (9510211321464660800429) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (9510211321464660800429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9510211321464660800429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P02AtanMagnitude = N3.frac (9510211321464660800429) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9510211321464660800429 : Int) * 937373016550000000000 = (9510211321464660800429 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P02AtanArgument = q11EdgeS002G026082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P02AtanMagnitude = q11EdgeS002G026082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P02AtanMagnitude = N3.frac (9510211321464660800429) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (9510211321464660800429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8572838304914660800428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (9510211321464660800429 : Int) = (937373016550000000000 : Int) * 1 * (9510211321464660800429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P02AtanMagnitude) = N3.frac (937373016550000000000) (9510211321464660800429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P02AtanReduced = N3.frac (937373016550000000000) (9510211321464660800429) := rfl
  have hInt14 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 9510211321464660800429 = (937373016550000000000 : Int) * 9510211321464660800429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P02AtanMagnitude) = q11EdgeS002G026082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P02AtanIndex_exact : atIdx q11EdgeS002G026082P02AtanReduced = q11EdgeS002G026082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P02AtanReduced = N3.frac (937373016550000000000) (9510211321464660800429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9510211321464660800429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9510211321464660800428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 9510211321464660800429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011227189064660800428 rfl
  have hBridge13 : q11EdgeS002G026082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082P02AtanIndex]
theorem q11EdgeS002G026082P02AtanRatio_exact : (q11EdgeS002G026082P02AtanReduced - (q11EdgeS002G026082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P02AtanReduced * ((q11EdgeS002G026082P02AtanIndex : Rat) / 4)) = q11EdgeS002G026082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P02AtanReduced = N3.frac (937373016550000000000) (9510211321464660800429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 9510211321464660800429) * (9510211321464660800429 : Int) = (937373016550000000000 : Int) * 9510211321464660800429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082P02AtanReduced - ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (9510211321464660800429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9510211321464660800429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082P02AtanReduced * ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P02AtanReduced * ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (9510211321464660800429 : Int) = (937373016550000000000 : Int) * 9510211321464660800429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P02AtanReduced - ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P02AtanReduced * ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (9510211321464660800429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P02AtanRatio = N3.frac (937373016550000000000) (9510211321464660800429) := rfl
  have hInt35 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9510211321464660800429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 9510211321464660800429 = (937373016550000000000 : Int) * 9510211321464660800429 := rfl
  have hBridge38 : ((q11EdgeS002G026082P02AtanReduced - ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P02AtanReduced * ((q11EdgeS002G026082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P02AtanDown_exact : rdn q11EdgeS002G026082P02AtanRatio = q11EdgeS002G026082P02AtanDown := by
  have hBridge1 : q11EdgeS002G026082P02AtanRatio = N3.frac (937373016550000000000) (9510211321464660800429) := rfl
  have hInt2 : 0 < (9510211321464660800429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108373252330 : Int) * 9510211321464660800429 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7477457590048210750430 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((108373252330 : Int)+1) * 9510211321464660800429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032753731416450049998 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P02AtanRatio) = N3.frac (108373252330) 1099511627776 := root129_rdn_cert (108373252330 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108373252330 : Int) * 549755813888 = (54186626165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P02AtanRatio) = q11EdgeS002G026082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P02AtanUp_exact : rup q11EdgeS002G026082P02AtanRatio = q11EdgeS002G026082P02AtanUp := by
  have hBridge1 : q11EdgeS002G026082P02AtanRatio = N3.frac (937373016550000000000) (9510211321464660800429) := rfl
  have hInt2 : 0 < (9510211321464660800429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108373252331 : Int)-1) * 9510211321464660800429 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7477457590048210750429 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (108373252331 : Int) * 9510211321464660800429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2032753731416450049999 rfl
  have hBridge5 : (rup q11EdgeS002G026082P02AtanRatio) = N3.frac (108373252331) 1099511627776 := root129_rup_cert (108373252331 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P02AtanUp = N3.frac (108373252331) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108373252331 : Int) * 1099511627776 = (108373252331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P02AtanRatio) = q11EdgeS002G026082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P02AtanH0 : Rat := ((248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS002G026082P02AtanH1 : Rat := ((273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673 : Rat) / (99 * 2 ^ 312))
def q11EdgeS002G026082P02AtanH2 : Rat := ((2714267942490749043865223259796821824890507122737580476009196453218502091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G026082P02AtanH3 : Rat := ((8975254015780232652814765177259879762985089108239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G026082P02AtanH4 : Rat := ((3298120289843921066976959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G026082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P02AtanP1 : Rat := ((2936190455145462607225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G026082P02AtanP2 : Rat := ((8621214388887318862808077444850694622200625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G026082P02AtanP3 : Rat := ((25313527400413668037971765958995383479743004410631964279524515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G026082P02AtanP4 : Rat := ((74325337539157746838356925464625189739619066326222584429966034750646064101117750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G026082P02AtanP5 : Rat := ((218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G026082P02AtanP6 : Rat := ((640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G026082P02AtanH6_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 6 0 = q11EdgeS002G026082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P02AtanH5_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 5 1 = q11EdgeS002G026082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2936190455145462607225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH6)) = q11EdgeS002G026082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P02AtanDown ^ 2) 5 0 q11EdgeS002G026082P02AtanH6 q11EdgeS002G026082P02AtanH5 q11EdgeS002G026082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5c4f401608cb457 : q11EdgeS002G026082P02AtanH4 = N3.frac (3298120289843921066976959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanH4_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 4 2 = q11EdgeS002G026082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH4 = N3.frac (3298120289843921066976959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5c4f401608cb457
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2936190455145462607225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2936190455145462607225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH5) = N3.frac (-2936190455145462607225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2936190455145462607225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298120289843921066976959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH5)) = N3.frac (3298120289843921066976959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298120289843921066976959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298120289843921066976959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH5)) = q11EdgeS002G026082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P02AtanDown ^ 2) 4 1 q11EdgeS002G026082P02AtanH5 q11EdgeS002G026082P02AtanH4 q11EdgeS002G026082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8de9c2570f902b3 : q11EdgeS002G026082P02AtanH3 = N3.frac (8975254015780232652814765177259879762985089108239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanH3_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 3 3 = q11EdgeS002G026082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH3 = N3.frac (8975254015780232652814765177259879762985089108239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d8de9c2570f902b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P02AtanH4 = N3.frac (3298120289843921066976959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5c4f401608cb457
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2936190455145462607225 : Int) * (3298120289843921066976959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9683909314961307652933532167445917305141928775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH4) = N3.frac (-9683909314961307652933532167445917305141928775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9683909314961307652933532167445917305141928775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8975254015780232652814765177259879762985089108239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH4)) = N3.frac (8975254015780232652814765177259879762985089108239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8975254015780232652814765177259879762985089108239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8975254015780232652814765177259879762985089108239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH4)) = q11EdgeS002G026082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P02AtanDown ^ 2) 3 2 q11EdgeS002G026082P02AtanH4 q11EdgeS002G026082P02AtanH3 q11EdgeS002G026082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e73627f7ca9aab6a : q11EdgeS002G026082P02AtanH2 = N3.frac (2714267942490749043865223259796821824890507122737580476009196453218502091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanH2_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 2 4 = q11EdgeS002G026082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH2 = N3.frac (2714267942490749043865223259796821824890507122737580476009196453218502091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e73627f7ca9aab6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P02AtanH3 = N3.frac (8975254015780232652814765177259879762985089108239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d8de9c2570f902b3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2936190455145462607225 : Int) * (8975254015780232652814765177259879762985089108239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3764722167662843191788012332976050856026406048378519967032627881203825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH3) = N3.frac (-3764722167662843191788012332976050856026406048378519967032627881203825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3764722167662843191788012332976050856026406048378519967032627881203825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2714267942490749043865223259796821824890507122737580476009196453218502091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH3)) = N3.frac (2714267942490749043865223259796821824890507122737580476009196453218502091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2714267942490749043865223259796821824890507122737580476009196453218502091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2714267942490749043865223259796821824890507122737580476009196453218502091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH3)) = q11EdgeS002G026082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P02AtanDown ^ 2) 2 3 q11EdgeS002G026082P02AtanH3 q11EdgeS002G026082P02AtanH2 q11EdgeS002G026082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56a96f6402bf583a : q11EdgeS002G026082P02AtanH1 = N3.frac (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanH1_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 1 5 = q11EdgeS002G026082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH1 = N3.frac (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56a96f6402bf583a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P02AtanH2 = N3.frac (2714267942490749043865223259796821824890507122737580476009196453218502091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e73627f7ca9aab6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2936190455145462607225 : Int) * (2714267942490749043865223259796821824890507122737580476009196453218502091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1593921525089730152003877111644644949691189532061790565935680130737714829630825492353194841495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH2) = N3.frac (-1593921525089730152003877111644644949691189532061790565935680130737714829630825492353194841495) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1593921525089730152003877111644644949691189532061790565935680130737714829630825492353194841495 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH2)) = N3.frac (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH2)) = q11EdgeS002G026082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P02AtanDown ^ 2) 1 4 q11EdgeS002G026082P02AtanH2 q11EdgeS002G026082P02AtanH1 q11EdgeS002G026082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_047afb9cf5c8fa21 : q11EdgeS002G026082P02AtanH0 = N3.frac (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanH0_exact : hsum (-q11EdgeS002G026082P02AtanDown ^ 2) 0 6 = q11EdgeS002G026082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge8 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (-2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P02AtanH0 = N3.frac (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_047afb9cf5c8fa21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P02AtanH1 = N3.frac (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56a96f6402bf583a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2936190455145462607225 : Int) * (273748157324090085156729389699274182323313690302975480560050152127595296696779870409044261677673 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-803776726648651770284727636140654304345082862689301881412464324575855450569215977458333737022102954735274467150987425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH1) = N3.frac (-803776726648651770284727636140654304345082862689301881412464324575855450569215977458333737022102954735274467150987425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-803776726648651770284727636140654304345082862689301881412464324575855450569215977458333737022102954735274467150987425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH1)) = N3.frac (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P02AtanDown ^ 2)) * q11EdgeS002G026082P02AtanH1)) = q11EdgeS002G026082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P02AtanDown ^ 2) 0 5 q11EdgeS002G026082P02AtanH1 q11EdgeS002G026082P02AtanH0 q11EdgeS002G026082P02AtanH1_exact hBridge33
theorem q11EdgeS002G026082P02AtanP0_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1986f3922cdc1571 : q11EdgeS002G026082P02AtanP1 = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanP1_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP1 = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1986f3922cdc1571
  have hBridge2 : q11EdgeS002G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge10 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2936190455145462607225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02AtanP0 * (q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2936190455145462607225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2936190455145462607225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P02AtanP0 * (q11EdgeS002G026082P02AtanDown ^ 2)) = q11EdgeS002G026082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02AtanDown ^ 2) 0 q11EdgeS002G026082P02AtanP0 q11EdgeS002G026082P02AtanP1 q11EdgeS002G026082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e53dfa70159f5cf : q11EdgeS002G026082P02AtanP2 = N3.frac (8621214388887318862808077444850694622200625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanP2_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP2 = N3.frac (8621214388887318862808077444850694622200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e53dfa70159f5cf
  have hBridge2 : q11EdgeS002G026082P02AtanP1 = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1986f3922cdc1571
  have hBridge3 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge10 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2936190455145462607225 : Int) * (2936190455145462607225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8621214388887318862808077444850694622200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02AtanP1 * (q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (8621214388887318862808077444850694622200625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8621214388887318862808077444850694622200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8621214388887318862808077444850694622200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P02AtanP1 * (q11EdgeS002G026082P02AtanDown ^ 2)) = q11EdgeS002G026082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02AtanDown ^ 2) 1 q11EdgeS002G026082P02AtanP1 q11EdgeS002G026082P02AtanP2 q11EdgeS002G026082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e1081cbfd79e4d8 : q11EdgeS002G026082P02AtanP3 = N3.frac (25313527400413668037971765958995383479743004410631964279524515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanP3_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP3 = N3.frac (25313527400413668037971765958995383479743004410631964279524515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e1081cbfd79e4d8
  have hBridge2 : q11EdgeS002G026082P02AtanP2 = N3.frac (8621214388887318862808077444850694622200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e53dfa70159f5cf
  have hBridge3 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge10 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8621214388887318862808077444850694622200625 : Int) * (2936190455145462607225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (25313527400413668037971765958995383479743004410631964279524515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02AtanP2 * (q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (25313527400413668037971765958995383479743004410631964279524515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25313527400413668037971765958995383479743004410631964279524515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (25313527400413668037971765958995383479743004410631964279524515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P02AtanP2 * (q11EdgeS002G026082P02AtanDown ^ 2)) = q11EdgeS002G026082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02AtanDown ^ 2) 2 q11EdgeS002G026082P02AtanP2 q11EdgeS002G026082P02AtanP3 q11EdgeS002G026082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0fc193f1865b46ce : q11EdgeS002G026082P02AtanP4 = N3.frac (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanP4_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP4 = N3.frac (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fc193f1865b46ce
  have hBridge2 : q11EdgeS002G026082P02AtanP3 = N3.frac (25313527400413668037971765958995383479743004410631964279524515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e1081cbfd79e4d8
  have hBridge3 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge10 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25313527400413668037971765958995383479743004410631964279524515625 : Int) * (2936190455145462607225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02AtanP3 * (q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P02AtanP3 * (q11EdgeS002G026082P02AtanDown ^ 2)) = q11EdgeS002G026082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02AtanDown ^ 2) 3 q11EdgeS002G026082P02AtanP3 q11EdgeS002G026082P02AtanP4 q11EdgeS002G026082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_665c954b7594935b : q11EdgeS002G026082P02AtanP5 = N3.frac (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanP5_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP5 = N3.frac (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_665c954b7594935b
  have hBridge2 : q11EdgeS002G026082P02AtanP4 = N3.frac (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fc193f1865b46ce
  have hBridge3 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge10 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74325337539157746838356925464625189739619066326222584429966034750646064101117750390625 : Int) * (2936190455145462607225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02AtanP4 * (q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P02AtanP4 * (q11EdgeS002G026082P02AtanDown ^ 2)) = q11EdgeS002G026082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02AtanDown ^ 2) 4 q11EdgeS002G026082P02AtanP4 q11EdgeS002G026082P02AtanP5 q11EdgeS002G026082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f8ec467a1ce3a422 : q11EdgeS002G026082P02AtanP6 = N3.frac (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanP6_exact : (q11EdgeS002G026082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P02AtanP6 = N3.frac (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8ec467a1ce3a422
  have hBridge2 : q11EdgeS002G026082P02AtanP5 = N3.frac (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_665c954b7594935b
  have hBridge3 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54186626165 : Int) * (54186626165 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936190455145462607225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P02AtanDown ^ 2) = (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanDown) := pow_two q11EdgeS002G026082P02AtanDown
  have hBridge10 : (q11EdgeS002G026082P02AtanDown ^ 2) = N3.frac (2936190455145462607225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218233346657939722387414083818042821279252812490001976874830426725905828330044022765358710492922074697265625 : Int) * (2936190455145462607225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P02AtanP5 * (q11EdgeS002G026082P02AtanDown ^ 2)) = N3.frac (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P02AtanP5 * (q11EdgeS002G026082P02AtanDown ^ 2)) = q11EdgeS002G026082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P02AtanDown ^ 2) 5 q11EdgeS002G026082P02AtanP5 q11EdgeS002G026082P02AtanP6 q11EdgeS002G026082P02AtanP5_exact hBridge19
def q11EdgeS002G026082P02AtanSeries : QI := ⟨((52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Rat) / (1287 * 2 ^ 507)), ((52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G026082P02AtanShifted : QI := ⟨((52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Rat) / (1287 * 2 ^ 507)), ((52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G026082P02AtanPositive : QI := ⟨((75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353 : Rat) / (122737884521484375 * 2 ^ 507)), ((75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G026082P02AtanValue : QI := ⟨((809542246187 : Rat) / 549755813888), ((202385561547 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a31372859fa9d4c3 : q11EdgeS002G026082P02AtanSeries.lo = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a06c5f0a47e1d333 : q11EdgeS002G026082P02AtanSeries.hi = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanSeries_exact : atser q11EdgeS002G026082P02AtanRatio = q11EdgeS002G026082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P02AtanRatio q11EdgeS002G026082P02AtanDown q11EdgeS002G026082P02AtanUp q11EdgeS002G026082P02AtanH0 q11EdgeS002G026082P02AtanP6 q11EdgeS002G026082P02AtanSeries
    q11EdgeS002G026082P02AtanDown_exact q11EdgeS002G026082P02AtanUp_exact q11EdgeS002G026082P02AtanH0_exact q11EdgeS002G026082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02AtanDown = N3.frac (54186626165) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082P02AtanUp = N3.frac (108373252331) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P02AtanH0 = N3.frac (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_047afb9cf5c8fa21
  have hBridge7 : q11EdgeS002G026082P02AtanP6 = N3.frac (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8ec467a1ce3a422
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (54186626165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54186626165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (54186626165 : Int) * (248847334533706768518715270438369282764640145154979768206707922684725037693637110456462457253928722545415520479432998751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (13484197488534663257453815165320791997386733226264224687955234651860918773320647903475143679575928166124438042807937474485348919915 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanH0) = N3.frac (13484197488534663257453815165320791997386733226264224687955234651860918773320647903475143679575928166124438042807937474485348919915) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54186626165 : Int) * (640774669451493554427576197304473242779270188845023411335717560497798585722853431612160421750902473225572752618829835390869140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) = N3.frac (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) / (13 : Rat)) = N3.frac (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((13484197488534663257453815165320791997386733226264224687955234651860918773320647903475143679575928166124438042807937474485348919915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanH0) - ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) / (13 : Rat))) = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((13484197488534663257453815165320791997386733226264224687955234651860918773320647903475143679575928166124438042807937474485348919915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (34721417469569526834674151970389772288725599334474236710721550762719983270029965195855530041424887068048032464166557030073512777481689453125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (52979532127188386622998553162110760932138492072505431029146647839279090973390735057010548787830181638333846095286829634449185472489920271392992354265518255 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanH0) + ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) / (13 : Rat))) = N3.frac (52979532127188386622998553162110760932138492072505431029146647839279090973390735057010548787830181638333846095286829634449185472489920271392992354265518255) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((108373252331 : Int) * 549755813888 - (54186626165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G026082P02AtanUp - q11EdgeS002G026082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((52979532127188386622998553162110760932138492072505431029146647839279090973390735057010548787830181638333846095286829634449185472489920271392992354265518255 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanH0) + ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P02AtanUp - q11EdgeS002G026082P02AtanDown)) = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082P02AtanSeries.lo = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a31372859fa9d4c3
  have hBridge52 : q11EdgeS002G026082P02AtanSeries.hi = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a06c5f0a47e1d333
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanH0) - ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) / (13 : Rat))) = q11EdgeS002G026082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanH0) + ((q11EdgeS002G026082P02AtanDown * q11EdgeS002G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P02AtanUp - q11EdgeS002G026082P02AtanDown)) = q11EdgeS002G026082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8832f64a4c9f0dc1 : q11EdgeS002G026082P02AtanShifted.lo = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46c3111c5a641b15 : q11EdgeS002G026082P02AtanShifted.hi = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanShifted_exact : atanS q11EdgeS002G026082P02AtanReduced = q11EdgeS002G026082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P02AtanReduced q11EdgeS002G026082P02AtanRatio q11EdgeS002G026082P02AtanIndex q11EdgeS002G026082P02AtanSeries q11EdgeS002G026082P02AtanShifted
    q11EdgeS002G026082P02AtanIndex_exact q11EdgeS002G026082P02AtanRatio_exact q11EdgeS002G026082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02AtanSeries.lo = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a31372859fa9d4c3
  have hBridge5 : q11EdgeS002G026082P02AtanSeries.hi = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a06c5f0a47e1d333
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082P02AtanSeries.lo) = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * 1) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * 1 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082P02AtanSeries.hi) = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082P02AtanShifted.lo = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8832f64a4c9f0dc1
  have hBridge17 : q11EdgeS002G026082P02AtanShifted.hi = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46c3111c5a641b15
  have hInt18 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082P02AtanSeries.lo) = q11EdgeS002G026082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082P02AtanSeries.hi) = q11EdgeS002G026082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c0e788acdff94d18 : q11EdgeS002G026082P02AtanPositive.lo = N3.frac (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9832330963aa7f6 : q11EdgeS002G026082P02AtanPositive.hi = N3.frac (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P02AtanPositive_exact : atanP q11EdgeS002G026082P02AtanMagnitude = q11EdgeS002G026082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P02AtanMagnitude q11EdgeS002G026082P02AtanReduced q11EdgeS002G026082P02AtanShifted q11EdgeS002G026082P02AtanPositive
    q11EdgeS002G026082P02AtanReduced_exact q11EdgeS002G026082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02AtanMagnitude = N3.frac (9510211321464660800429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (9510211321464660800429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8572838304914660800428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P02AtanShifted.lo = N3.frac (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8832f64a4c9f0dc1
  have hBridge24 : q11EdgeS002G026082P02AtanShifted.hi = N3.frac (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46c3111c5a641b15
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (52979532127678827343733011414282161766457804210627799902390033809879156281867035524278741946166953361312693039486377639863400599890608936517411790689980591 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353 : Int) * 100000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P02AtanShifted.hi) = N3.frac (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) - (52979532127181511782339578395797495450048354897592263360478421940410368106339716500323082854721402243385643967647356124021280494197965715863050979753799505 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871 : Int) * 200000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P02AtanShifted.lo) = N3.frac (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P02AtanPositive.lo = N3.frac (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0e788acdff94d18
  have hBridge46 : q11EdgeS002G026082P02AtanPositive.hi = N3.frac (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9832330963aa7f6
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P02AtanShifted.hi) = q11EdgeS002G026082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P02AtanShifted.lo) = q11EdgeS002G026082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P02AtanValue_exact : atanI q11EdgeS002G026082P02AtanArgument = q11EdgeS002G026082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P02AtanArgument q11EdgeS002G026082P02AtanMagnitude q11EdgeS002G026082P02AtanPositive q11EdgeS002G026082P02AtanValue
    q11EdgeS002G026082P02AtanMagnitude_exact q11EdgeS002G026082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02AtanArgument = N3.frac (9510211321464660800429) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (9510211321464660800429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9510211321464660800429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P02AtanPositive.lo = N3.frac (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0e788acdff94d18
  have hBridge10 : q11EdgeS002G026082P02AtanPositive.hi = N3.frac (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9832330963aa7f6
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1619084492374 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43623353068016928600274662989045529457940397051224739055931300111243668727851090154224883967854992197491309288689787193492893227373633846453123389582055106028751896444928 rfl
  have hInt13 : (75727936303167825735186834183196570159486091762163688107933889647334451641330914829769841997800588450450902886786402956962243147692777822611627348377984749436135148340353 : Int) * 1099511627776 < ((1619084492374 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7803083850468601022613217135675174996439709311780929694862107978840855148770200765388990651571749138607215643831816949437558544776689650368578453771544893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P02AtanPositive.lo) = N3.frac (1619084492374) 1099511627776 := root129_rdn_cert (1619084492374 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1619084492376 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44344232642619267891263560105674899799483465445394526470250184995834135240660128446821097102191087857661511247919847533586094886710846472233453648359103887170034410192895 rfl
  have hInt17 : (75727936303215253443248973636550123974555472846846009028077915029371952001946541780799532032368245297002159160197774402809197727015099895589001699956496556548844731775871 : Int) * 1099511627776 ≤ (1619084492376 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7082204275866261731624320019045804654896640917611142280543223094250388635961162472792777517235653478437013684601756609344356885439477024588248194994496112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G026082P02AtanPositive.hi) = N3.frac (1619084492376) 1099511627776 := root129_rup_cert (1619084492376 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P02AtanValue.lo = N3.frac (809542246187) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G026082P02AtanValue.hi = N3.frac (202385561547) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619084492374 : Int) * 549755813888 = (809542246187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P02AtanPositive.lo) = q11EdgeS002G026082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619084492376 : Int) * 137438953472 = (202385561547 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P02AtanPositive.hi) = q11EdgeS002G026082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P02 : EV := ⟨⟨((-13878028415 : Rat) / 34359738368), ((-444096909277 : Rat) / 1099511627776)⟩, ⟨((1409755268309 : Rat) / 2199023255552), ((1409755268311 : Rat) / 2199023255552)⟩, ⟨((809542246187 : Rat) / 549755813888), ((202385561547 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G026082P02AtU_exact : edge q11EdgeS002G026082P02U q11EdgeS002G026082Y = q11EdgeS002G026082P02 := by
  refine q11Edge082_exact q11EdgeS002G026082P02U q11EdgeS002G026082Y q11EdgeS002G026082P02LogArgument q11EdgeS002G026082P02AtanArgument q11EdgeS002G026082P02LogValue q11EdgeS002G026082P02AtanValue q11EdgeS002G026082P02
    q11EdgeS002G026082P02LogArgument_exact q11EdgeS002G026082P02AtanArgument_exact q11EdgeS002G026082P02LogValue_exact q11EdgeS002G026082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P02U = N3.frac (9510211321464660800429) (5033510732905781605000) := rfl
  have hBridge5 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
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
  have hInt17 : 0 < (5033510732905781605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033510732905781604999 rfl
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (9510211321464660800429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9510211321464660800429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P02LogValue.lo = N3.frac (1409755268309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082P02LogValue.hi = N3.frac (1409755268311) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1409755268309 : Int) * (2199023255552 : Int) = (1409755268309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) = N3.frac (1409755268309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1409755268311 : Int) * (2199023255552 : Int) = (1409755268311 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) = N3.frac (1409755268311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P02AtanValue.lo = N3.frac (809542246187) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G026082P02AtanValue.hi = N3.frac (202385561547) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1409755268309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-789267987243 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) - (1 : Rat)) = N3.frac (-789267987243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9510211321464660800429 : Int) * (-789267987243 : Int) * (11068807158730405397910215720960000 : Int) = (-7506105347948004072708318140927247 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7506105347948004072708318140927247) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (809542246187 : Int) * (4323752796379064608558678016 : Int) = (1185692277082767070929453125 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.lo) = N3.frac (1185692277082767070929453125) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7506105347948004072708318140927247 : Int) * 4323752796379064608558678016 + (1185692277082767070929453125 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (-4470733118616120371128918140927247 : Int) * 11068807158730405397910215720960000 * 4323752796379064608558678016 := rfl
  have hBridge57 : ((q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.lo)) = N3.frac (-4470733118616120371128918140927247) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1409755268311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-789267987241 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) - (1 : Rat)) = N3.frac (-789267987241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9510211321464660800429 : Int) * (-789267987241 : Int) * (11068807158730405397910215720960000 : Int) = (-7506105347928983650065388819326389 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7506105347928983650065388819326389) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1080938199094766152139669504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (202385561547 : Int) * (1080938199094766152139669504 : Int) = (296423069271057929066953125 : Int) * 1006702146581156321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.hi) = N3.frac (296423069271057929066953125) (1080938199094766152139669504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080938199094766152139669504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7506105347928983650065388819326389 : Int) * 1080938199094766152139669504 + (296423069271057929066953125 : Int) * 11068807158730405397910215720960000) * (11068807158730405397910215720960000 : Int) = (-4470733118593350456419788819326389 : Int) * 11068807158730405397910215720960000 * 1080938199094766152139669504 := rfl
  have hBridge77 : ((q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.hi)) = N3.frac (-4470733118593350456419788819326389) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-444096909280 : Int) * 11068807158730405397910215720960000 ≤ (-4470733118616120371128918140927247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6828008239445352739629799548387328 rfl
  have hInt80 : (-4470733118616120371128918140927247 : Int) * 1099511627776 < ((-444096909280 : Int)+1) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4240798919285052658280416172572671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.lo))) = N3.frac (-444096909280) 1099511627776 := root129_rdn_cert (-444096909280 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-444096909277 : Int)-1) * 11068807158730405397910215720960000 < (-4470733118593350456419788819326389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9726179908140007904859345844699135 rfl
  have hInt84 : (-4470733118593350456419788819326389 : Int) * 1099511627776 ≤ (-444096909277 : Int) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1342627250590397493050869876260864 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.hi))) = N3.frac (-444096909277) 1099511627776 := root129_rup_cert (-444096909277 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P02.g.lo = N3.frac (-13878028415) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-444096909280 : Int) * 34359738368 = (-13878028415 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.lo))) = q11EdgeS002G026082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P02.g.hi = N3.frac (-444096909277) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-444096909277 : Int) * 1099511627776 = (-444096909277 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P02AtanValue.hi))) = q11EdgeS002G026082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P02.l.lo = N3.frac (1409755268309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1409755268309 : Int) * 2199023255552 = (1409755268309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.lo) = q11EdgeS002G026082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P02.l.hi = N3.frac (1409755268311) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1409755268311 : Int) * 2199023255552 = (1409755268311 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P02LogValue.hi) = q11EdgeS002G026082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P02.a.lo = N3.frac (809542246187) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809542246187 : Int) * 549755813888 = (809542246187 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G026082P02AtanValue.lo = q11EdgeS002G026082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P02.a.hi = N3.frac (202385561547) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (202385561547 : Int) * 137438953472 = (202385561547 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G026082P02AtanValue.hi = q11EdgeS002G026082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P02_exact : edge (q11EdgeS002G026082X - pinnedEdge 2) q11EdgeS002G026082Y = q11EdgeS002G026082P02 := by
  rw [q11EdgeS002G026082P02U_exact]
  exact q11EdgeS002G026082P02AtU_exact

end Li2Lean.P0.Q11Data
end
