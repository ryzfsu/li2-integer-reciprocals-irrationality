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
def q11EdgeS002G026082P00U : Rat := ((10768589004691106201679 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082P00LogArgument : Rat := ((116841177324110235878373499257431174622419041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082P00AtanArgument : Rat := ((10768589004691106201679 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082P00U_exact : q11EdgeS002G026082X - pinnedEdge 0 = q11EdgeS002G026082P00U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (8 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (10768589004691106201679 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 0) = N3.frac (10768589004691106201679) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P00U = N3.frac (10768589004691106201679) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10768589004691106201679 : Int) * 5033510732905781605000 = (10768589004691106201679 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 0) = q11EdgeS002G026082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P00LogArgument_exact : q11EdgeS002G026082P00U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P00LogArgument := by
  have hBridge1 : q11EdgeS002G026082P00U = N3.frac (10768589004691106201679) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10768589004691106201679 : Int) * (10768589004691106201679 : Int) * (25336230298277698684051810035956376025000000 : Int) = (115962509151954189304470999257431174622419041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082P00U * q11EdgeS002G026082P00U) = N3.frac (115962509151954189304470999257431174622419041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00U ^ 2) = (q11EdgeS002G026082P00U * q11EdgeS002G026082P00U) := pow_two q11EdgeS002G026082P00U
  have hBridge8 : (q11EdgeS002G026082P00U ^ 2) = N3.frac (115962509151954189304470999257431174622419041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115962509151954189304470999257431174622419041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (116841177324110235878373499257431174622419041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P00U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (116841177324110235878373499257431174622419041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P00LogArgument = N3.frac (116841177324110235878373499257431174622419041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116841177324110235878373499257431174622419041 : Int) * 25336230298277698684051810035956376025000000 = (116841177324110235878373499257431174622419041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P00U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P00AtanArgument_exact : q11EdgeS002G026082P00U / q11EdgeS002G026082Y = q11EdgeS002G026082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P00U = N3.frac (10768589004691106201679) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10768589004691106201679 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (10768589004691106201679 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P00U / q11EdgeS002G026082Y) = N3.frac (10768589004691106201679) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P00AtanArgument = N3.frac (10768589004691106201679) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10768589004691106201679 : Int) * 937373016550000000000 = (10768589004691106201679 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P00U / q11EdgeS002G026082Y) = q11EdgeS002G026082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P00LogK : Int := 2
def q11EdgeS002G026082P00LogDown : Rat := ((316908414251 : Rat) / 274877906944)
def q11EdgeS002G026082P00LogUp : Rat := ((1267633657005 : Rat) / 1099511627776)
def q11EdgeS002G026082P00LogY : Rat := ((42030507307 : Rat) / 591786321195)
theorem q11EdgeS002G026082P00LogK_exact : logRed q11EdgeS002G026082P00LogArgument = q11EdgeS002G026082P00LogK := by
  have hBridge1 : q11EdgeS002G026082P00LogArgument = N3.frac (116841177324110235878373499257431174622419041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9517158830044102376056534962376980504001439 : Int) * 116841177324110235878373499257431174622419041 + (43889561682682349420661621259276481107758813 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P00LogArgument.num = (116841177324110235878373499257431174622419041 : Int) ∧ q11EdgeS002G026082P00LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (-9517158830044102376056534962376980504001439) (43889561682682349420661621259276481107758813) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116841177324110235878373499257431174622419041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116841177324110235878373499257431174622419041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116841177324110235878373499257431174622419041 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116841177324110235878373499257431174622419041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (116841177324110235878373499257431174622419041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P00LogArgument / pow2z (2 : Int)) = N3.frac (116841177324110235878373499257431174622419041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116841177324110235878373499257431174622419041 : Int) * 3 ≤ (4 : Int) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54856152800112471309708462803008492532742877 rfl
  have hBridge42 : (q11EdgeS002G026082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101344921193110794736207240143825504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101344921193110794736207240143825504099999999 rfl
  have hInt45 : (2 : Int) * 101344921193110794736207240143825504100000000 ≤ (116841177324110235878373499257431174622419041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147833689586109118162706017484642515667257123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116841177324110235878373499257431174622419041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G026082P00LogDown_exact : rdn (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK) = q11EdgeS002G026082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogArgument = N3.frac (116841177324110235878373499257431174622419041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116841177324110235878373499257431174622419041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (116841177324110235878373499257431174622419041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK) = N3.frac (116841177324110235878373499257431174622419041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101344921193110794736207240143825504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267633657004 : Int) * 101344921193110794736207240143825504100000000 ≤ (116841177324110235878373499257431174622419041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91485759086586011499719380656866236286882816 rfl
  have hInt18 : (116841177324110235878373499257431174622419041 : Int) * 1099511627776 < ((1267633657004 : Int)+1) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9859162106524783236487859486959267813117183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK)) = N3.frac (1267633657004) 1099511627776 := root129_rdn_cert (1267633657004 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P00LogDown = N3.frac (316908414251) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267633657004 : Int) * 274877906944 = (316908414251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK)) = q11EdgeS002G026082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P00LogUp_exact : rup (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK) = q11EdgeS002G026082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogArgument = N3.frac (116841177324110235878373499257431174622419041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116841177324110235878373499257431174622419041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (116841177324110235878373499257431174622419041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK) = N3.frac (116841177324110235878373499257431174622419041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101344921193110794736207240143825504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267633657005 : Int)-1) * 101344921193110794736207240143825504100000000 < (116841177324110235878373499257431174622419041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91485759086586011499719380656866236286882815 rfl
  have hInt18 : (116841177324110235878373499257431174622419041 : Int) * 1099511627776 ≤ (1267633657005 : Int) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9859162106524783236487859486959267813117184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK)) = N3.frac (1267633657005) 1099511627776 := root129_rup_cert (1267633657005 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P00LogUp = N3.frac (1267633657005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267633657005 : Int) * 1099511627776 = (1267633657005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P00LogArgument / pow2z q11EdgeS002G026082P00LogK)) = q11EdgeS002G026082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P00LogY_exact : logCoordinate q11EdgeS002G026082P00LogDown = q11EdgeS002G026082P00LogY := by
  have hBridge1 : q11EdgeS002G026082P00LogDown = N3.frac (316908414251) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((316908414251 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (42030507307 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P00LogDown - (1 : Rat)) = N3.frac (42030507307) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((316908414251 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (591786321195 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P00LogDown + (1 : Rat)) = N3.frac (591786321195) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42030507307 : Int) * 274877906944 * (591786321195 : Int) = (42030507307 : Int) * 274877906944 * (591786321195 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P00LogDown - (1 : Rat)) / (q11EdgeS002G026082P00LogDown + (1 : Rat))) = N3.frac (42030507307) (591786321195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P00LogDown = ((q11EdgeS002G026082P00LogDown - (1 : Rat)) / (q11EdgeS002G026082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P00LogDown = N3.frac (42030507307) (591786321195) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt23 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42030507307 : Int) * 591786321195 = (42030507307 : Int) * 591786321195 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P00LogDown = q11EdgeS002G026082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P00LogH0 : Rat := ((45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452 : Rat) / 45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125)
def q11EdgeS002G026082P00LogH1 : Rat := ((43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423 : Rat) / 128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125)
def q11EdgeS002G026082P00LogH2 : Rat := ((73762540309769132963660517164040160508059401786815860629879180114121952 : Rat) / 367483420890082742693264299096770102499692091319510287211143144252078125)
def q11EdgeS002G026082P00LogH3 : Rat := ((150493387335394188940457188014681690950738465423 : Rat) / 1049319891359406946364363148043929735238193983125)
def q11EdgeS002G026082P00LogH4 : Rat := ((47755810140604725827636 : Rat) / 428035727720958752056475)
def q11EdgeS002G026082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P00LogP1 : Rat := ((1766563544483780392249 : Rat) / 350211049953511706228025)
def q11EdgeS002G026082P00LogP2 : Rat := ((3120746756699097544732250608836596299278001 : Rat) / 122647779509541071652977510810329449573295400625)
def q11EdgeS002G026082P00LogP3 : Rat := ((5512997451950619590289587145297416298573367711006317119276614249 : Rat) / 42952607636503177717394528465856245746717257426955747855847899977515625)
def q11EdgeS002G026082P00LogP4 : Rat := ((9739060319447936326190209329262326811103382820260556906952713754514862616513882556001 : Rat) / 15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625)
def q11EdgeS002G026082P00LogP5 : Rat := ((17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249 : Rat) / 5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625)
def q11EdgeS002G026082P00LogP6 : Rat := ((30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001 : Rat) / 1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625)
theorem q11EdgeS002G026082P00LogH6_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 6 0 = q11EdgeS002G026082P00LogH6 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P00LogH5_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 5 1 = q11EdgeS002G026082P00LogH5 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766563544483780392249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 350211049953511706228025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH6)) = q11EdgeS002G026082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 5 0 q11EdgeS002G026082P00LogH6 q11EdgeS002G026082P00LogH5 q11EdgeS002G026082P00LogH6_exact hBridge32
theorem q11EdgeS002G026082P00LogH4_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 4 2 = q11EdgeS002G026082P00LogH4 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH4 = N3.frac (47755810140604725827636) (428035727720958752056475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3852321549488628768508275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766563544483780392249 : Int) * (1 : Int) * (3852321549488628768508275 : Int) = (1766563544483780392249 : Int) * 350211049953511706228025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH5) = N3.frac (1766563544483780392249) (3852321549488628768508275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3852321549488628768508275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428035727720958752056475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3852321549488628768508275 + (1766563544483780392249 : Int) * 9) * (428035727720958752056475 : Int) = (47755810140604725827636 : Int) * 9 * 3852321549488628768508275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH5)) = N3.frac (47755810140604725827636) (428035727720958752056475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428035727720958752056475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428035727720958752056475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47755810140604725827636 : Int) * 428035727720958752056475 = (47755810140604725827636 : Int) * 428035727720958752056475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH5)) = q11EdgeS002G026082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 4 1 q11EdgeS002G026082P00LogH5 q11EdgeS002G026082P00LogH4 q11EdgeS002G026082P00LogH5_exact hBridge32
theorem q11EdgeS002G026082P00LogH3_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 3 3 = q11EdgeS002G026082P00LogH3 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH3 = N3.frac (150493387335394188940457188014681690950738465423) (1049319891359406946364363148043929735238193983125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P00LogH4 = N3.frac (47755810140604725827636) (428035727720958752056475) := rfl
  have hInt19 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428035727720958752056475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149902841622772420909194735434847105034027711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766563544483780392249 : Int) * (47755810140604725827636 : Int) * (149902841622772420909194735434847105034027711875 : Int) = (84363673231681147323207511404940845244393364 : Int) * 350211049953511706228025 * 428035727720958752056475 := rfl
  have hBridge23 : ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH4) = N3.frac (84363673231681147323207511404940845244393364) (149902841622772420909194735434847105034027711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149902841622772420909194735434847105034027711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1049319891359406946364363148043929735238193983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149902841622772420909194735434847105034027711875 + (84363673231681147323207511404940845244393364 : Int) * 7) * (1049319891359406946364363148043929735238193983125 : Int) = (150493387335394188940457188014681690950738465423 : Int) * 7 * 149902841622772420909194735434847105034027711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH4)) = N3.frac (150493387335394188940457188014681690950738465423) (1049319891359406946364363148043929735238193983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1049319891359406946364363148043929735238193983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1049319891359406946364363148043929735238193983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150493387335394188940457188014681690950738465423 : Int) * 1049319891359406946364363148043929735238193983125 = (150493387335394188940457188014681690950738465423 : Int) * 1049319891359406946364363148043929735238193983125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH4)) = q11EdgeS002G026082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 3 2 q11EdgeS002G026082P00LogH4 q11EdgeS002G026082P00LogH3 q11EdgeS002G026082P00LogH4_exact hBridge32
theorem q11EdgeS002G026082P00LogH2_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 2 4 = q11EdgeS002G026082P00LogH2 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH2 = N3.frac (73762540309769132963660517164040160508059401786815860629879180114121952) (367483420890082742693264299096770102499692091319510287211143144252078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P00LogH3 = N3.frac (150493387335394188940457188014681690950738465423) (1049319891359406946364363148043929735238193983125) := rfl
  have hInt19 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1049319891359406946364363148043929735238193983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766563544483780392249 : Int) * (150493387335394188940457188014681690950738465423 : Int) * (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) = (265856131752584425007657344686140008120983522913803187650551263706327 : Int) * 350211049953511706228025 * 1049319891359406946364363148043929735238193983125 := rfl
  have hBridge23 : ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH3) = N3.frac (265856131752584425007657344686140008120983522913803187650551263706327) (367483420890082742693264299096770102499692091319510287211143144252078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367483420890082742693264299096770102499692091319510287211143144252078125 + (265856131752584425007657344686140008120983522913803187650551263706327 : Int) * 5) * (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) = (73762540309769132963660517164040160508059401786815860629879180114121952 : Int) * 5 * 367483420890082742693264299096770102499692091319510287211143144252078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH3)) = N3.frac (73762540309769132963660517164040160508059401786815860629879180114121952) (367483420890082742693264299096770102499692091319510287211143144252078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73762540309769132963660517164040160508059401786815860629879180114121952 : Int) * 367483420890082742693264299096770102499692091319510287211143144252078125 = (73762540309769132963660517164040160508059401786815860629879180114121952 : Int) * 367483420890082742693264299096770102499692091319510287211143144252078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH3)) = q11EdgeS002G026082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 2 3 q11EdgeS002G026082P00LogH3 q11EdgeS002G026082P00LogH2 q11EdgeS002G026082P00LogH3_exact hBridge32
theorem q11EdgeS002G026082P00LogH1_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 1 5 = q11EdgeS002G026082P00LogH1 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH1 = N3.frac (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423) (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P00LogH2 = N3.frac (73762540309769132963660517164040160508059401786815860629879180114121952) (367483420890082742693264299096770102499692091319510287211143144252078125) := rfl
  have hInt19 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367483420890082742693264299096770102499692091319510287211143144252078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766563544483780392249 : Int) * (73762540309769132963660517164040160508059401786815860629879180114121952 : Int) * (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) = (130306214659753488034434131525971936161939803311215255751947505246475065938406326522781550048 : Int) * 350211049953511706228025 * 367483420890082742693264299096770102499692091319510287211143144252078125 := rfl
  have hBridge23 : ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH2) = N3.frac (130306214659753488034434131525971936161939803311215255751947505246475065938406326522781550048) (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 + (130306214659753488034434131525971936161939803311215255751947505246475065938406326522781550048 : Int) * 3) * (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) = (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423 : Int) * 3 * 128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH2)) = N3.frac (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423) (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423 : Int) * 128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 = (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423 : Int) * 128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH2)) = q11EdgeS002G026082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 1 4 q11EdgeS002G026082P00LogH2 q11EdgeS002G026082P00LogH1 q11EdgeS002G026082P00LogH2_exact hBridge32
theorem q11EdgeS002G026082P00LogH0_exact : hsum (q11EdgeS002G026082P00LogY ^ 2) 0 6 = q11EdgeS002G026082P00LogH0 := by
  have hBridge1 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt2 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge6 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge8 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P00LogH0 = N3.frac (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452) (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P00LogH1 = N3.frac (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423) (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125) := rfl
  have hInt19 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1766563544483780392249 : Int) * (43029224438134465047640906443527373286675873404586803569675967239932146903780788820559903034423 : Int) * (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) = (76013859239818924399955596660803650605668643116698907930674298525709384587034465223219643245507752840906564289387327 : Int) * 350211049953511706228025 * 128696754670424134678819416936004204051541800803826764941772059204057015513527147482111364453125 := rfl
  have hBridge23 : ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH1) = N3.frac (76013859239818924399955596660803650605668643116698907930674298525709384587034465223219643245507752840906564289387327) (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 + (76013859239818924399955596660803650605668643116698907930674298525709384587034465223219643245507752840906564289387327 : Int) * 1) * (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) = (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452 : Int) * 1 * 45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH1)) = N3.frac (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452) (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452 : Int) * 45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 = (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452 : Int) * 45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P00LogY ^ 2) * q11EdgeS002G026082P00LogH1)) = q11EdgeS002G026082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 0 5 q11EdgeS002G026082P00LogH1 q11EdgeS002G026082P00LogH0 q11EdgeS002G026082P00LogH1_exact hBridge32
theorem q11EdgeS002G026082P00LogP0_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P00LogP0 := by
  have hBridge1 : q11EdgeS002G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P00LogP1_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P00LogP1 := by
  have hBridge1 : q11EdgeS002G026082P00LogP1 = N3.frac (1766563544483780392249) (350211049953511706228025) := rfl
  have hBridge2 : q11EdgeS002G026082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt4 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge8 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge10 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1766563544483780392249 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 1 * 350211049953511706228025 := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogP0 * (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1766563544483780392249 : Int) * 350211049953511706228025 = (1766563544483780392249 : Int) * 350211049953511706228025 := rfl
  have hBridge19 : (q11EdgeS002G026082P00LogP0 * (q11EdgeS002G026082P00LogY ^ 2)) = q11EdgeS002G026082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 0 q11EdgeS002G026082P00LogP0 q11EdgeS002G026082P00LogP1 q11EdgeS002G026082P00LogP0_exact hBridge19
theorem q11EdgeS002G026082P00LogP2_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P00LogP2 := by
  have hBridge1 : q11EdgeS002G026082P00LogP2 = N3.frac (3120746756699097544732250608836596299278001) (122647779509541071652977510810329449573295400625) := rfl
  have hBridge2 : q11EdgeS002G026082P00LogP1 = N3.frac (1766563544483780392249) (350211049953511706228025) := rfl
  have hBridge3 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt4 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge8 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge10 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge9.trans hBridge8
  have hInt11 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122647779509541071652977510810329449573295400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1766563544483780392249 : Int) * (1766563544483780392249 : Int) * (122647779509541071652977510810329449573295400625 : Int) = (3120746756699097544732250608836596299278001 : Int) * 350211049953511706228025 * 350211049953511706228025 := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogP1 * (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (3120746756699097544732250608836596299278001) (122647779509541071652977510810329449573295400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122647779509541071652977510810329449573295400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122647779509541071652977510810329449573295400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3120746756699097544732250608836596299278001 : Int) * 122647779509541071652977510810329449573295400625 = (3120746756699097544732250608836596299278001 : Int) * 122647779509541071652977510810329449573295400625 := rfl
  have hBridge19 : (q11EdgeS002G026082P00LogP1 * (q11EdgeS002G026082P00LogY ^ 2)) = q11EdgeS002G026082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 1 q11EdgeS002G026082P00LogP1 q11EdgeS002G026082P00LogP2 q11EdgeS002G026082P00LogP1_exact hBridge19
theorem q11EdgeS002G026082P00LogP3_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P00LogP3 := by
  have hBridge1 : q11EdgeS002G026082P00LogP3 = N3.frac (5512997451950619590289587145297416298573367711006317119276614249) (42952607636503177717394528465856245746717257426955747855847899977515625) := rfl
  have hBridge2 : q11EdgeS002G026082P00LogP2 = N3.frac (3120746756699097544732250608836596299278001) (122647779509541071652977510810329449573295400625) := rfl
  have hBridge3 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt4 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge8 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge10 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge9.trans hBridge8
  have hInt11 : (122647779509541071652977510810329449573295400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42952607636503177717394528465856245746717257426955747855847899977515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3120746756699097544732250608836596299278001 : Int) * (1766563544483780392249 : Int) * (42952607636503177717394528465856245746717257426955747855847899977515625 : Int) = (5512997451950619590289587145297416298573367711006317119276614249 : Int) * 122647779509541071652977510810329449573295400625 * 350211049953511706228025 := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogP2 * (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (5512997451950619590289587145297416298573367711006317119276614249) (42952607636503177717394528465856245746717257426955747855847899977515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42952607636503177717394528465856245746717257426955747855847899977515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42952607636503177717394528465856245746717257426955747855847899977515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5512997451950619590289587145297416298573367711006317119276614249 : Int) * 42952607636503177717394528465856245746717257426955747855847899977515625 = (5512997451950619590289587145297416298573367711006317119276614249 : Int) * 42952607636503177717394528465856245746717257426955747855847899977515625 := rfl
  have hBridge19 : (q11EdgeS002G026082P00LogP2 * (q11EdgeS002G026082P00LogY ^ 2)) = q11EdgeS002G026082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 2 q11EdgeS002G026082P00LogP2 q11EdgeS002G026082P00LogP3 q11EdgeS002G026082P00LogP2_exact hBridge19
theorem q11EdgeS002G026082P00LogP4_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P00LogP4 := by
  have hBridge1 : q11EdgeS002G026082P00LogP4 = N3.frac (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001) (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625) := rfl
  have hBridge2 : q11EdgeS002G026082P00LogP3 = N3.frac (5512997451950619590289587145297416298573367711006317119276614249) (42952607636503177717394528465856245746717257426955747855847899977515625) := rfl
  have hBridge3 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt4 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge8 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge10 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge9.trans hBridge8
  have hInt11 : (42952607636503177717394528465856245746717257426955747855847899977515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5512997451950619590289587145297416298573367711006317119276614249 : Int) * (1766563544483780392249 : Int) * (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 : Int) = (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001 : Int) * 42952607636503177717394528465856245746717257426955747855847899977515625 * 350211049953511706228025 := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogP3 * (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001) (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001 : Int) * 15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 = (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001 : Int) * 15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 := rfl
  have hBridge19 : (q11EdgeS002G026082P00LogP3 * (q11EdgeS002G026082P00LogY ^ 2)) = q11EdgeS002G026082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 3 q11EdgeS002G026082P00LogP3 q11EdgeS002G026082P00LogP4 q11EdgeS002G026082P00LogP3_exact hBridge19
theorem q11EdgeS002G026082P00LogP5_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P00LogP5 := by
  have hBridge1 : q11EdgeS002G026082P00LogP5 = N3.frac (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249) (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625) := rfl
  have hBridge2 : q11EdgeS002G026082P00LogP4 = N3.frac (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001) (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625) := rfl
  have hBridge3 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt4 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge8 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge10 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge9.trans hBridge8
  have hInt11 : (15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9739060319447936326190209329262326811103382820260556906952713754514862616513882556001 : Int) * (1766563544483780392249 : Int) * (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 : Int) = (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249 : Int) * 15042477818621002754667204576935556317712678016031699798388941984889781034048627627779250390625 * 350211049953511706228025 := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogP4 * (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249) (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249 : Int) * 5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 = (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249 : Int) * 5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 := rfl
  have hBridge19 : (q11EdgeS002G026082P00LogP4 * (q11EdgeS002G026082P00LogY ^ 2)) = q11EdgeS002G026082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 4 q11EdgeS002G026082P00LogP4 q11EdgeS002G026082P00LogP5 q11EdgeS002G026082P00LogP4_exact hBridge19
theorem q11EdgeS002G026082P00LogP6_exact : (q11EdgeS002G026082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P00LogP6 := by
  have hBridge1 : q11EdgeS002G026082P00LogP6 = N3.frac (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001) (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625) := rfl
  have hBridge2 : q11EdgeS002G026082P00LogP5 = N3.frac (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249) (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625) := rfl
  have hBridge3 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hInt4 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge8 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge10 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge9.trans hBridge8
  have hInt11 : (5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17204668917865284941360110089821394438202958163842228282236524335422091759956095024646337595440082488836249 : Int) * (1766563544483780392249 : Int) * (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 : Int) = (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001 : Int) * 5268041950761671798874423269410682234962554128810724265888394711975716835389394430381596156345905361815373726572265625 * 350211049953511706228025 := rfl
  have hBridge15 : (q11EdgeS002G026082P00LogP5 * (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001) (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001 : Int) * 1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 = (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001 : Int) * 1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 := rfl
  have hBridge19 : (q11EdgeS002G026082P00LogP5 * (q11EdgeS002G026082P00LogY ^ 2)) = q11EdgeS002G026082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00LogY ^ 2) 5 q11EdgeS002G026082P00LogP5 q11EdgeS002G026082P00LogP6 q11EdgeS002G026082P00LogP5_exact hBridge19
def q11EdgeS002G026082P00LogPositive : QI := ⟨((840345827143 : Rat) / 549755813888), ((105043228393 : Rat) / 68719476736)⟩
theorem q11EdgeS002G026082P00LogPositive_exact : logPos q11EdgeS002G026082P00LogArgument q11EdgeS002G026082P00LogK = q11EdgeS002G026082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P00LogArgument q11EdgeS002G026082P00LogK q11EdgeS002G026082P00LogDown q11EdgeS002G026082P00LogUp q11EdgeS002G026082P00LogY q11EdgeS002G026082P00LogH0 q11EdgeS002G026082P00LogP6 q11EdgeS002G026082P00LogPositive
    q11EdgeS002G026082P00LogDown_exact q11EdgeS002G026082P00LogUp_exact q11EdgeS002G026082P00LogY_exact q11EdgeS002G026082P00LogH0_exact q11EdgeS002G026082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00LogDown = N3.frac (316908414251) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G026082P00LogUp = N3.frac (1267633657005) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P00LogY = N3.frac (42030507307) (591786321195) := rfl
  have hBridge7 : q11EdgeS002G026082P00LogH0 = N3.frac (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452) (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125) := rfl
  have hBridge8 : q11EdgeS002G026082P00LogP6 = N3.frac (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001) (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (316908414251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316908414250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (591786321195 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591786321194 rfl
  have hInt15 : (0 : Int) * 591786321195 ≤ (42030507307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42030507307 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G026082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42030507307 : Int) * (45147039437978566536992243568285529438618631745164006516086940167651286754029631258487986758649364737261326224963215452 : Int) * (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) = (1897552970987375314142438179099148698532224009551457937787787751763739212943194728304394933231131370040370307066827152861501307764 : Int) * 591786321195 * 45071025578738747612592287971624725788012963102047307608156265869125577369442596793264767115403856984420419660673828125 := rfl
  have hBridge21 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0) = N3.frac (1897552970987375314142438179099148698532224009551457937787787751763739212943194728304394933231131370040370307066827152861501307764) (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1897552970987375314142438179099148698532224009551457937787787751763739212943194728304394933231131370040370307066827152861501307764 : Int) * (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) = (3795105941974750628284876358198297397064448019102915875575575503527478425886389456608789866462262740080740614133654305723002615528 : Int) * 1 * 26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) = N3.frac (3795105941974750628284876358198297397064448019102915875575575503527478425886389456608789866462262740080740614133654305723002615528) (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1091802267952605655635066706876483586904024174598891824245830628184883648440883420881704578928992087624604571898375319315491704672784617342585838623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42030507307 : Int) * (30393140905214024158177994173176387908589323588866833542300516683556082377346170107751631891262792885554183049332572704749834001 : Int) * (1091802267952605655635066706876483586904024174598891824245830628184883648440883420881704578928992087624604571898375319315491704672784617342585838623046875 : Int) = (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * 591786321195 * 1844926502775391098629103734629595060632118155660493517713523480091974903595225741422021749217988170644276988319811648017339747380547119140625 := rfl
  have hBridge31 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) = N3.frac (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307) (1091802267952605655635066706876483586904024174598891824245830628184883648440883420881704578928992087624604571898375319315491704672784617342585838623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (591786321195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42030507307 : Int) * (42030507307 : Int) * (350211049953511706228025 : Int) = (1766563544483780392249 : Int) * 591786321195 * 591786321195 := rfl
  have hBridge36 : (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) = N3.frac (1766563544483780392249) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G026082P00LogY ^ 2) = (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogY) := pow_two q11EdgeS002G026082P00LogY
  have hBridge38 : (q11EdgeS002G026082P00LogY ^ 2) = N3.frac (1766563544483780392249) (350211049953511706228025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 350211049953511706228025 - (1766563544483780392249 : Int) * 1) * (350211049953511706228025 : Int) = (348444486409027925835776 : Int) * 1 * 350211049953511706228025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2)) = N3.frac (348444486409027925835776) (350211049953511706228025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1091802267952605655635066706876483586904024174598891824245830628184883648440883420881704578928992087624604571898375319315491704672784617342585838623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (350211049953511706228025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1086294908648535116062608792102882778297889751707676040829831225516583413548927441242267356146747011876006914848055833789603627461597952003276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348444486409027925835776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * 350211049953511706228025 * (1086294908648535116062608792102882778297889751707676040829831225516583413548927441242267356146747011876006914848055833789603627461597952003276800000000000 : Int) = (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * 1091802267952605655635066706876483586904024174598891824245830628184883648440883420881704578928992087624604571898375319315491704672784617342585838623046875 * (348444486409027925835776 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))) = N3.frac (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307) (1086294908648535116062608792102882778297889751707676040829831225516583413548927441242267356146747011876006914848055833789603627461597952003276800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1086294908648535116062608792102882778297889751707676040829831225516583413548927441242267356146747011876006914848055833789603627461597952003276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * (543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 : Int) = (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * 1 * 1086294908648535116062608792102882778297889751707676040829831225516583413548927441242267356146747011876006914848055833789603627461597952003276800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2)))) = N3.frac (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307) (543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G026082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G026082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G026082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G026082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1267633657005 : Int) * 274877906944 - (316908414251 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G026082P00LogUp - q11EdgeS002G026082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267633657004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (316908414251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1267633657004 : Int) = (1 : Int) * 1099511627776 * (316908414251 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G026082P00LogUp - q11EdgeS002G026082P00LogDown) / q11EdgeS002G026082P00LogDown) = N3.frac (1) (1267633657004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3802032180269872906219130772360089724042614130976866142904409289308041947421246044347935746513614541566024201968195418263612696115592832011468800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3795105941974750628284876358198297397064448019102915875575575503527478425886389456608789866462262740080740614133654305723002615528 : Int) * 543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 - (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * 26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375) * (3802032180269872906219130772360089724042614130976866142904409289308041947421246044347935746513614541566024201968195418263612696115592832011468800000000000 : Int) = (540975166698771924963118126804583673249080129583182964415917014850957229619906433215784969849735352065875388345213870691896967482196865598095701188990467 : Int) * 26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 * 543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) = N3.frac (540975166698771924963118126804583673249080129583182964415917014850957229619906433215784969849735352065875388345213870691896967482196865598095701188990467) (3802032180269872906219130772360089724042614130976866142904409289308041947421246044347935746513614541566024201968195418263612696115592832011468800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G026082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3802032180269872906219130772360089724042614130976866142904409289308041947421246044347935746513614541566024201968195418263612696115592832011468800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((540975166698771924963118126804583673249080129583182964415917014850957229619906433215784969849735352065875388345213870691896967482196865598095701188990467 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3802032180269872906219130772360089724042614130976866142904409289308041947421246044347935746513614541566024201968195418263612696115592832011468800000000000) * (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 : Int) = (56754989638703712733991389206075120650890876589400011876230560404936578916833960984551248984063801029555096231618556029489918057393728561224734361162664711106283 : Int) * 3802032180269872906219130772360089724042614130976866142904409289308041947421246044347935746513614541566024201968195418263612696115592832011468800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogK : Rat) * L2.lo)) = N3.frac (56754989638703712733991389206075120650890876589400011876230560404936578916833960984551248984063801029555096231618556029489918057393728561224734361162664711106283) (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3795105941974750628284876358198297397064448019102915875575575503527478425886389456608789866462262740080740614133654305723002615528 : Int) * 543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 + (1277439130899278636779174707902293595391830013164054911049614560058079327105342133982319941546895045833512705399388238540096651586067545307 : Int) * 26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375) * (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 : Int) = (108195033339757961822190143341099716338998152338703690007220262323942384844749449265272888927922220909011408975171107973954511783507285390243581226924953 : Int) * 26672416419727549257657579156155845021188838863131851542285331155378164762942779764013860484833260541524066580228214960911474609375 * 543147454324267558031304396051441389148944875853838020414915612758291706774463720621133678073373505938003457424027916894801813730798976001638400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) = N3.frac (108195033339757961822190143341099716338998152338703690007220262323942384844749449265272888927922220909011408975171107973954511783507285390243581226924953) (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267633657004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((108195033339757961822190143341099716338998152338703690007220262323942384844749449265272888927922220909011408975171107973954511783507285390243581226924953 : Int) * 1267633657004 + (1 : Int) * 760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000) * (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 : Int) = (108195033340357824749347792271791681674491962190635183481906101510904062765165979888995972265377889945379461351811130108430765276605266083297021226924953 : Int) * 760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 * 1267633657004 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogUp - q11EdgeS002G026082P00LogDown) / q11EdgeS002G026082P00LogDown)) = N3.frac (108195033340357824749347792271791681674491962190635183481906101510904062765165979888995972265377889945379461351811130108430765276605266083297021226924953) (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G026082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108195033340357824749347792271791681674491962190635183481906101510904062765165979888995972265377889945379461351811130108430765276605266083297021226924953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000) * (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 : Int) = (56754989638733177565936944859541082378779723688176507310231524476865454077886034078377528040430955226329684023677823694855044105291832620354779579305882325012757 : Int) * 760406436053974581243826154472017944808522826195373228580881857861608389484249208869587149302722908313204840393639083652722539223118566402293760000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogUp - q11EdgeS002G026082P00LogDown) / q11EdgeS002G026082P00LogDown)) + ((q11EdgeS002G026082P00LogK : Rat) * L2.hi)) = N3.frac (56754989638733177565936944859541082378779723688176507310231524476865454077886034078377528040430955226329684023677823694855044105291832620354779579305882325012757) (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1680691654286 : Int) * 37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 ≤ (56754989638703712733991389206075120650890876589400011876230560404936578916833960984551248984063801029555096231618556029489918057393728561224734361162664711106283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6640499581026363777023906553550310629544544896005770834697207544206937057187230678250871354585055419654806380680591628057689586118020815128952426182007070916608 rfl
  have hInt114 : (56754989638703712733991389206075120650890876589400011876230560404936578916833960984551248984063801029555096231618556029489918057393728561224734361162664711106283 : Int) * 1099511627776 < ((1680691654286 : Int)+1) * 37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30488720929421613822772292395278690581809108726815187592103664421691910085598375223584438669961961587825898716665066753422903149385815434983047573817992929083391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogK : Rat) * L2.lo))) = N3.frac (1680691654286) 1099511627776 := root129_rdn_cert (1680691654286 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1680691654288 : Int)-1) * 37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 < (56754989638733177565936944859541082378779723688176507310231524476865454077886034078377528040430955226329684023677823694855044105291832620354779579305882325012757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908204405182567728386663245105158989910443920216395487707012003367134006666086207882529326454870610677299095427931554439234288923156834151159386683929035538431 rfl
  have hInt118 : (56754989638733177565936944859541082378779723688176507310231524476865454077886034078377528040430955226329684023677823694855044105291832620354779579305882325012757 : Int) * 1099511627776 ≤ (1680691654288 : Int) * 37129220510447977599796198948829001211353653622820958426800871965898847142785605901835310024547017007480705097345658381480592735503836250112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35221016105265409871409535703723842221443209702604562939093859962531713136119519693952780698092146396803406001917726827041358446580679415960840613316070964461568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogUp - q11EdgeS002G026082P00LogDown) / q11EdgeS002G026082P00LogDown)) + ((q11EdgeS002G026082P00LogK : Rat) * L2.hi))) = N3.frac (1680691654288) 1099511627776 := root129_rup_cert (1680691654288 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G026082P00LogPositive.lo = N3.frac (840345827143) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G026082P00LogPositive.hi = N3.frac (105043228393) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1680691654286 : Int) * 549755813888 = (840345827143 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogK : Rat) * L2.lo))) = q11EdgeS002G026082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1680691654288 : Int) * 68719476736 = (105043228393 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P00LogY * q11EdgeS002G026082P00LogP6) / ((1 : Rat) - (q11EdgeS002G026082P00LogY ^ 2))))) + ((q11EdgeS002G026082P00LogUp - q11EdgeS002G026082P00LogDown) / q11EdgeS002G026082P00LogDown)) + ((q11EdgeS002G026082P00LogK : Rat) * L2.hi))) = q11EdgeS002G026082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G026082P00LogValue : QI := ⟨((840345827143 : Rat) / 549755813888), ((105043228393 : Rat) / 68719476736)⟩
theorem q11EdgeS002G026082P00LogValue_exact : logI q11EdgeS002G026082P00LogArgument = q11EdgeS002G026082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P00LogArgument q11EdgeS002G026082P00LogK q11EdgeS002G026082P00LogPositive q11EdgeS002G026082P00LogValue q11EdgeS002G026082P00LogK_exact q11EdgeS002G026082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00LogArgument = N3.frac (116841177324110235878373499257431174622419041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (116841177324110235878373499257431174622419041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116841177324110235878373499257431174622419040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P00LogPositive.lo = N3.frac (840345827143) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G026082P00LogPositive.hi = N3.frac (105043228393) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G026082P00LogValue.lo = N3.frac (840345827143) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G026082P00LogValue.hi = N3.frac (105043228393) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (840345827143 : Int) * 549755813888 = (840345827143 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G026082P00LogPositive.lo = q11EdgeS002G026082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105043228393 : Int) * 68719476736 = (105043228393 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G026082P00LogPositive.hi = q11EdgeS002G026082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P00AtanMagnitude : Rat := ((10768589004691106201679 : Rat) / 937373016550000000000)
def q11EdgeS002G026082P00AtanReduced : Rat := ((937373016550000000000 : Rat) / 10768589004691106201679)
def q11EdgeS002G026082P00AtanRatio : Rat := ((937373016550000000000 : Rat) / 10768589004691106201679)
def q11EdgeS002G026082P00AtanDown : Rat := ((95709152871 : Rat) / 1099511627776)
def q11EdgeS002G026082P00AtanUp : Rat := ((11963644109 : Rat) / 137438953472)
def q11EdgeS002G026082P00AtanIndex : Nat := 0
theorem q11EdgeS002G026082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P00AtanArgument = q11EdgeS002G026082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P00AtanArgument = N3.frac (10768589004691106201679) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (10768589004691106201679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10768589004691106201679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P00AtanMagnitude = N3.frac (10768589004691106201679) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10768589004691106201679 : Int) * 937373016550000000000 = (10768589004691106201679 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P00AtanArgument = q11EdgeS002G026082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P00AtanMagnitude = q11EdgeS002G026082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P00AtanMagnitude = N3.frac (10768589004691106201679) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (10768589004691106201679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9831215988141106201678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (10768589004691106201679 : Int) = (937373016550000000000 : Int) * 1 * (10768589004691106201679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P00AtanMagnitude) = N3.frac (937373016550000000000) (10768589004691106201679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P00AtanReduced = N3.frac (937373016550000000000) (10768589004691106201679) := rfl
  have hInt14 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 10768589004691106201679 = (937373016550000000000 : Int) * 10768589004691106201679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P00AtanMagnitude) = q11EdgeS002G026082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P00AtanIndex_exact : atIdx q11EdgeS002G026082P00AtanReduced = q11EdgeS002G026082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P00AtanReduced = N3.frac (937373016550000000000) (10768589004691106201679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10768589004691106201679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10768589004691106201678 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 10768589004691106201679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3269604872291106201678 rfl
  have hBridge13 : q11EdgeS002G026082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082P00AtanIndex]
theorem q11EdgeS002G026082P00AtanRatio_exact : (q11EdgeS002G026082P00AtanReduced - (q11EdgeS002G026082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P00AtanReduced * ((q11EdgeS002G026082P00AtanIndex : Rat) / 4)) = q11EdgeS002G026082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P00AtanReduced = N3.frac (937373016550000000000) (10768589004691106201679) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 10768589004691106201679) * (10768589004691106201679 : Int) = (937373016550000000000 : Int) * 10768589004691106201679 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082P00AtanReduced - ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (10768589004691106201679) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10768589004691106201679 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082P00AtanReduced * ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P00AtanReduced * ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (10768589004691106201679 : Int) = (937373016550000000000 : Int) * 10768589004691106201679 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P00AtanReduced - ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P00AtanReduced * ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (10768589004691106201679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P00AtanRatio = N3.frac (937373016550000000000) (10768589004691106201679) := rfl
  have hInt35 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10768589004691106201679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 10768589004691106201679 = (937373016550000000000 : Int) * 10768589004691106201679 := rfl
  have hBridge38 : ((q11EdgeS002G026082P00AtanReduced - ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P00AtanReduced * ((q11EdgeS002G026082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P00AtanDown_exact : rdn q11EdgeS002G026082P00AtanRatio = q11EdgeS002G026082P00AtanDown := by
  have hBridge1 : q11EdgeS002G026082P00AtanRatio = N3.frac (937373016550000000000) (10768589004691106201679) := rfl
  have hInt2 : 0 < (10768589004691106201679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95709152871 : Int) * 10768589004691106201679 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239068102208432129591 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((95709152871 : Int)+1) * 10768589004691106201679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5529520902482674072087 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P00AtanRatio) = N3.frac (95709152871) 1099511627776 := root129_rdn_cert (95709152871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95709152871 : Int) * 1099511627776 = (95709152871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P00AtanRatio) = q11EdgeS002G026082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P00AtanUp_exact : rup q11EdgeS002G026082P00AtanRatio = q11EdgeS002G026082P00AtanUp := by
  have hBridge1 : q11EdgeS002G026082P00AtanRatio = N3.frac (937373016550000000000) (10768589004691106201679) := rfl
  have hInt2 : 0 < (10768589004691106201679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95709152872 : Int)-1) * 10768589004691106201679 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5239068102208432129590 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (95709152872 : Int) * 10768589004691106201679 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5529520902482674072088 rfl
  have hBridge5 : (rup q11EdgeS002G026082P00AtanRatio) = N3.frac (95709152872) 1099511627776 := root129_rup_cert (95709152872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P00AtanUp = N3.frac (11963644109) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95709152872 : Int) * 137438953472 = (11963644109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P00AtanRatio) = q11EdgeS002G026082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P00AtanH0 : Rat := ((991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G026082P00AtanH1 : Rat := ((818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G026082P00AtanH2 : Rat := ((135315212533512868372153252557854589644845367291011372582849598756282090477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G026082P00AtanH3 : Rat := ((15982360705207724656267038380353084229295043433255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G026082P00AtanH4 : Rat := ((13215741838271360893884167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P00AtanP1 : Rat := ((9160241943284447542641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082P00AtanP2 : Rat := ((83910032459507631870447648787440503513254881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082P00AtanP3 : Rat := ((768636198797941261124311585830779680065379891954010861071948880721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082P00AtanP4 : Rat := ((7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082P00AtanP5 : Rat := ((64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082P00AtanP6 : Rat := ((590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082P00AtanH6_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 6 0 = q11EdgeS002G026082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P00AtanH5_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 5 1 = q11EdgeS002G026082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9160241943284447542641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH6)) = q11EdgeS002G026082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P00AtanDown ^ 2) 5 0 q11EdgeS002G026082P00AtanH6 q11EdgeS002G026082P00AtanH5 q11EdgeS002G026082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_600b9e0c135174b7 : q11EdgeS002G026082P00AtanH4 = N3.frac (13215741838271360893884167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanH4_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 4 2 = q11EdgeS002G026082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH4 = N3.frac (13215741838271360893884167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_600b9e0c135174b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9160241943284447542641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9160241943284447542641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH5) = N3.frac (-9160241943284447542641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9160241943284447542641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215741838271360893884167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH5)) = N3.frac (13215741838271360893884167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215741838271360893884167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215741838271360893884167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH5)) = q11EdgeS002G026082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P00AtanDown ^ 2) 4 1 q11EdgeS002G026082P00AtanH5 q11EdgeS002G026082P00AtanH4 q11EdgeS002G026082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ac03bcb2db597b0 : q11EdgeS002G026082P00AtanH3 = N3.frac (15982360705207724656267038380353084229295043433255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanH3_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 3 3 = q11EdgeS002G026082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH3 = N3.frac (15982360705207724656267038380353084229295043433255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ac03bcb2db597b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P00AtanH4 = N3.frac (13215741838271360893884167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_600b9e0c135174b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9160241943284447542641 : Int) * (13215741838271360893884167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13451043633172491996213539932289855274316362783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH4) = N3.frac (-13451043633172491996213539932289855274316362783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13451043633172491996213539932289855274316362783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15982360705207724656267038380353084229295043433255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH4)) = N3.frac (15982360705207724656267038380353084229295043433255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15982360705207724656267038380353084229295043433255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15982360705207724656267038380353084229295043433255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH4)) = q11EdgeS002G026082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P00AtanDown ^ 2) 3 2 q11EdgeS002G026082P00AtanH4 q11EdgeS002G026082P00AtanH3 q11EdgeS002G026082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7b34f2aeee0f88a3 : q11EdgeS002G026082P00AtanH2 = N3.frac (135315212533512868372153252557854589644845367291011372582849598756282090477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanH2_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 2 4 = q11EdgeS002G026082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH2 = N3.frac (135315212533512868372153252557854589644845367291011372582849598756282090477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b34f2aeee0f88a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P00AtanH3 = N3.frac (15982360705207724656267038380353084229295043433255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ac03bcb2db597b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9160241943284447542641 : Int) * (15982360705207724656267038380353084229295043433255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-146402290884545001152130999870027214774178553682257438502815748649926455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH3) = N3.frac (-146402290884545001152130999870027214774178553682257438502815748649926455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-146402290884545001152130999870027214774178553682257438502815748649926455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135315212533512868372153252557854589644845367291011372582849598756282090477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH3)) = N3.frac (135315212533512868372153252557854589644845367291011372582849598756282090477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135315212533512868372153252557854589644845367291011372582849598756282090477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135315212533512868372153252557854589644845367291011372582849598756282090477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH3)) = q11EdgeS002G026082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P00AtanDown ^ 2) 2 3 q11EdgeS002G026082P00AtanH3 q11EdgeS002G026082P00AtanH2 q11EdgeS002G026082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_97165e37990d09a0 : q11EdgeS002G026082P00AtanH1 = N3.frac (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanH1_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 1 5 = q11EdgeS002G026082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH1 = N3.frac (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97165e37990d09a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P00AtanH2 = N3.frac (135315212533512868372153252557854589644845367291011372582849598756282090477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b34f2aeee0f88a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9160241943284447542641 : Int) * (135315212533512868372153252557854589644845367291011372582849598756282090477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1239520085413933949679938736572141928723703192915842371681780401046791889474653567308581077529757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH2) = N3.frac (-1239520085413933949679938736572141928723703192915842371681780401046791889474653567308581077529757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1239520085413933949679938736572141928723703192915842371681780401046791889474653567308581077529757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH2)) = N3.frac (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH2)) = q11EdgeS002G026082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P00AtanDown ^ 2) 1 4 q11EdgeS002G026082P00AtanH2 q11EdgeS002G026082P00AtanH1 q11EdgeS002G026082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dd7fbaac459058a1 : q11EdgeS002G026082P00AtanH0 = N3.frac (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanH0_exact : hsum (-q11EdgeS002G026082P00AtanDown ^ 2) 0 6 = q11EdgeS002G026082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge8 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (-9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P00AtanH0 = N3.frac (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd7fbaac459058a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P00AtanH1 = N3.frac (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_97165e37990d09a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9160241943284447542641 : Int) * (818636448573308579873043540665561138335870131528563789314565677808414218757122651056914660237992489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2499635977507547629915950684052595993971659873215287214816036389886467901925792069708470099397543952130903507574355074483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH1) = N3.frac (-2499635977507547629915950684052595993971659873215287214816036389886467901925792069708470099397543952130903507574355074483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2499635977507547629915950684052595993971659873215287214816036389886467901925792069708470099397543952130903507574355074483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH1)) = N3.frac (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P00AtanDown ^ 2)) * q11EdgeS002G026082P00AtanH1)) = q11EdgeS002G026082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P00AtanDown ^ 2) 0 5 q11EdgeS002G026082P00AtanH1 q11EdgeS002G026082P00AtanH0 q11EdgeS002G026082P00AtanH1_exact hBridge33
theorem q11EdgeS002G026082P00AtanP0_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_44180a9f10071b6e : q11EdgeS002G026082P00AtanP1 = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanP1_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP1 = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44180a9f10071b6e
  have hBridge2 : q11EdgeS002G026082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge10 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9160241943284447542641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00AtanP0 * (q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9160241943284447542641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9160241943284447542641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P00AtanP0 * (q11EdgeS002G026082P00AtanDown ^ 2)) = q11EdgeS002G026082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00AtanDown ^ 2) 0 q11EdgeS002G026082P00AtanP0 q11EdgeS002G026082P00AtanP1 q11EdgeS002G026082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed6013a6bb839c2d : q11EdgeS002G026082P00AtanP2 = N3.frac (83910032459507631870447648787440503513254881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanP2_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP2 = N3.frac (83910032459507631870447648787440503513254881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed6013a6bb839c2d
  have hBridge2 : q11EdgeS002G026082P00AtanP1 = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44180a9f10071b6e
  have hBridge3 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge10 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9160241943284447542641 : Int) * (9160241943284447542641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (83910032459507631870447648787440503513254881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00AtanP1 * (q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (83910032459507631870447648787440503513254881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83910032459507631870447648787440503513254881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (83910032459507631870447648787440503513254881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P00AtanP1 * (q11EdgeS002G026082P00AtanDown ^ 2)) = q11EdgeS002G026082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00AtanDown ^ 2) 1 q11EdgeS002G026082P00AtanP1 q11EdgeS002G026082P00AtanP2 q11EdgeS002G026082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c5e946c458c5d773 : q11EdgeS002G026082P00AtanP3 = N3.frac (768636198797941261124311585830779680065379891954010861071948880721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanP3_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP3 = N3.frac (768636198797941261124311585830779680065379891954010861071948880721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5e946c458c5d773
  have hBridge2 : q11EdgeS002G026082P00AtanP2 = N3.frac (83910032459507631870447648787440503513254881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed6013a6bb839c2d
  have hBridge3 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge10 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83910032459507631870447648787440503513254881 : Int) * (9160241943284447542641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (768636198797941261124311585830779680065379891954010861071948880721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00AtanP2 * (q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (768636198797941261124311585830779680065379891954010861071948880721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (768636198797941261124311585830779680065379891954010861071948880721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (768636198797941261124311585830779680065379891954010861071948880721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P00AtanP2 * (q11EdgeS002G026082P00AtanDown ^ 2)) = q11EdgeS002G026082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00AtanDown ^ 2) 2 q11EdgeS002G026082P00AtanP2 q11EdgeS002G026082P00AtanP3 q11EdgeS002G026082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13121185d1143301 : q11EdgeS002G026082P00AtanP4 = N3.frac (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanP4_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP4 = N3.frac (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13121185d1143301
  have hBridge2 : q11EdgeS002G026082P00AtanP3 = N3.frac (768636198797941261124311585830779680065379891954010861071948880721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5e946c458c5d773
  have hBridge3 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge10 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (768636198797941261124311585830779680065379891954010861071948880721 : Int) * (9160241943284447542641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00AtanP3 * (q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P00AtanP3 * (q11EdgeS002G026082P00AtanDown ^ 2)) = q11EdgeS002G026082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00AtanDown ^ 2) 3 q11EdgeS002G026082P00AtanP3 q11EdgeS002G026082P00AtanP4 q11EdgeS002G026082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b52e23fcdf42088f : q11EdgeS002G026082P00AtanP5 = N3.frac (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanP5_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP5 = N3.frac (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b52e23fcdf42088f
  have hBridge2 : q11EdgeS002G026082P00AtanP4 = N3.frac (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13121185d1143301
  have hBridge3 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge10 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7040893547355624400134227875344623461139384902961612001153264555148148587120858870324161 : Int) * (9160241943284447542641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00AtanP4 * (q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P00AtanP4 * (q11EdgeS002G026082P00AtanDown ^ 2)) = q11EdgeS002G026082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00AtanDown ^ 2) 4 q11EdgeS002G026082P00AtanP4 q11EdgeS002G026082P00AtanP5 q11EdgeS002G026082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7cf49a3430ea0b57 : q11EdgeS002G026082P00AtanP6 = N3.frac (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanP6_exact : (q11EdgeS002G026082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P00AtanP6 = N3.frac (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7cf49a3430ea0b57
  have hBridge2 : q11EdgeS002G026082P00AtanP5 = N3.frac (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b52e23fcdf42088f
  have hBridge3 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (95709152871 : Int) * (95709152871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9160241943284447542641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P00AtanDown ^ 2) = (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanDown) := pow_two q11EdgeS002G026082P00AtanDown
  have hBridge10 : (q11EdgeS002G026082P00AtanDown ^ 2) = N3.frac (9160241943284447542641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64496288390687812234605949737999956237966524771862477365485983126327447827267537925434242005421897875540049201 : Int) * (9160241943284447542641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P00AtanP5 * (q11EdgeS002G026082P00AtanDown ^ 2)) = N3.frac (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P00AtanP5 * (q11EdgeS002G026082P00AtanDown ^ 2)) = q11EdgeS002G026082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P00AtanDown ^ 2) 5 q11EdgeS002G026082P00AtanP5 q11EdgeS002G026082P00AtanP6 q11EdgeS002G026082P00AtanP5_exact hBridge19
def q11EdgeS002G026082P00AtanSeries : QI := ⟨((1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Rat) / (5005 * 2 ^ 520)), ((1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G026082P00AtanShifted : QI := ⟨((1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Rat) / (5005 * 2 ^ 520)), ((1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G026082P00AtanPositive : QI := ⟨((486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173 : Rat) / (95462799072265625 * 2 ^ 520)), ((486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G026082P00AtanValue : QI := ⟨((407910078801 : Rat) / 274877906944), ((815820157603 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0bf352e049e79dba : q11EdgeS002G026082P00AtanSeries.lo = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9abe490ec4063ff3 : q11EdgeS002G026082P00AtanSeries.hi = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanSeries_exact : atser q11EdgeS002G026082P00AtanRatio = q11EdgeS002G026082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P00AtanRatio q11EdgeS002G026082P00AtanDown q11EdgeS002G026082P00AtanUp q11EdgeS002G026082P00AtanH0 q11EdgeS002G026082P00AtanP6 q11EdgeS002G026082P00AtanSeries
    q11EdgeS002G026082P00AtanDown_exact q11EdgeS002G026082P00AtanUp_exact q11EdgeS002G026082P00AtanH0_exact q11EdgeS002G026082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00AtanDown = N3.frac (95709152871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P00AtanUp = N3.frac (11963644109) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G026082P00AtanH0 = N3.frac (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd7fbaac459058a1
  have hBridge7 : q11EdgeS002G026082P00AtanP6 = N3.frac (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7cf49a3430ea0b57
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (95709152871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95709152871 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (95709152871 : Int) * (991666567085952259387612930537106975622965070366035765224987815878262866574558067862704990913455521150691817701933429875277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (94911567066289181790336890812552275667978834377956188980171824579005061822907054236338024214910580404670537007843210552198244856470267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanH0) = N3.frac (94911567066289181790336890812552275667978834377956188980171824579005061822907054236338024214910580404670537007843210552198244856470267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (95709152871 : Int) * (590801606102548278992542381605299137447117494575218288389387778039781926666494153192481335903038143561463311116431662999004685479841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) = N3.frac (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) / (13 : Rat)) = N3.frac (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((94911567066289181790336890812552275667978834377956188980171824579005061822907054236338024214910580404670537007843210552198244856470267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanH0) - ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) / (13 : Rat))) = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((94911567066289181790336890812552275667978834377956188980171824579005061822907054236338024214910580404670537007843210552198244856470267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56545121234901119736755196670007993529610608966598080371654879222508505138826400341526888865758178515468136428100391713996493763435376257773511 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1491633572084814198667374812916264647283305847619953022690217400157477914699018496011694281772004441434710640182260185962303416174263919696492486399777911298631 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanH0) + ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) / (13 : Rat))) = N3.frac (1491633572084814198667374812916264647283305847619953022690217400157477914699018496011694281772004441434710640182260185962303416174263919696492486399777911298631) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11963644109 : Int) * 1099511627776 - (95709152871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082P00AtanUp - q11EdgeS002G026082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1491633572084814198667374812916264647283305847619953022690217400157477914699018496011694281772004441434710640182260185962303416174263919696492486399777911298631 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanH0) + ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P00AtanUp - q11EdgeS002G026082P00AtanDown)) = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082P00AtanSeries.lo = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bf352e049e79dba
  have hBridge52 : q11EdgeS002G026082P00AtanSeries.hi = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9abe490ec4063ff3
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanH0) - ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) / (13 : Rat))) = q11EdgeS002G026082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanH0) + ((q11EdgeS002G026082P00AtanDown * q11EdgeS002G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P00AtanUp - q11EdgeS002G026082P00AtanDown)) = q11EdgeS002G026082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8331d89d6b994de6 : q11EdgeS002G026082P00AtanShifted.lo = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91259de79586a2ef : q11EdgeS002G026082P00AtanShifted.hi = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanShifted_exact : atanS q11EdgeS002G026082P00AtanReduced = q11EdgeS002G026082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P00AtanReduced q11EdgeS002G026082P00AtanRatio q11EdgeS002G026082P00AtanIndex q11EdgeS002G026082P00AtanSeries q11EdgeS002G026082P00AtanShifted
    q11EdgeS002G026082P00AtanIndex_exact q11EdgeS002G026082P00AtanRatio_exact q11EdgeS002G026082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00AtanSeries.lo = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bf352e049e79dba
  have hBridge5 : q11EdgeS002G026082P00AtanSeries.hi = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9abe490ec4063ff3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082P00AtanSeries.lo) = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082P00AtanSeries.hi) = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082P00AtanShifted.lo = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8331d89d6b994de6
  have hBridge17 : q11EdgeS002G026082P00AtanShifted.hi = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91259de79586a2ef
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082P00AtanSeries.lo) = q11EdgeS002G026082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082P00AtanSeries.hi) = q11EdgeS002G026082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1dc81cdb2e5a5963 : q11EdgeS002G026082P00AtanPositive.lo = N3.frac (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72264d483dab8102 : q11EdgeS002G026082P00AtanPositive.hi = N3.frac (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P00AtanPositive_exact : atanP q11EdgeS002G026082P00AtanMagnitude = q11EdgeS002G026082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P00AtanMagnitude q11EdgeS002G026082P00AtanReduced q11EdgeS002G026082P00AtanShifted q11EdgeS002G026082P00AtanPositive
    q11EdgeS002G026082P00AtanReduced_exact q11EdgeS002G026082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00AtanMagnitude = N3.frac (10768589004691106201679) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (10768589004691106201679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9831215988141106201678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P00AtanShifted.lo = N3.frac (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8331d89d6b994de6
  have hBridge24 : q11EdgeS002G026082P00AtanShifted.hi = N3.frac (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91259de79586a2ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1491633572100438550161706354034329541418420644980224756394255580767527995281943481564487208700706573480543417497915119752566056321855636814767324267735893629511 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P00AtanShifted.hi) = N3.frac (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1491633572084770658924023939054067345781869941464935222521313119635591740442017164462737385443741465730284006384803275497253778872644142396294641160059425695161 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P00AtanShifted.lo) = N3.frac (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P00AtanPositive.lo = N3.frac (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dc81cdb2e5a5963
  have hBridge46 : q11EdgeS002G026082P00AtanPositive.hi = N3.frac (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72264d483dab8102
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P00AtanShifted.hi) = q11EdgeS002G026082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P00AtanShifted.lo) = q11EdgeS002G026082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P00AtanValue_exact : atanI q11EdgeS002G026082P00AtanArgument = q11EdgeS002G026082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P00AtanArgument q11EdgeS002G026082P00AtanMagnitude q11EdgeS002G026082P00AtanPositive q11EdgeS002G026082P00AtanValue
    q11EdgeS002G026082P00AtanMagnitude_exact q11EdgeS002G026082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00AtanArgument = N3.frac (10768589004691106201679) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (10768589004691106201679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10768589004691106201679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P00AtanPositive.lo = N3.frac (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dc81cdb2e5a5963
  have hBridge10 : q11EdgeS002G026082P00AtanPositive.hi = N3.frac (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72264d483dab8102
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1631640315204 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221729118664982415468045350781536911944635394279643254046935434157990762391806453492918366276725018616399264542891967974668570222408044790749715329675851768901416527748661248 rfl
  have hInt13 : (486246524755092182873573299689858573597731237661982251095430781434001732069918920446558700188207015214284357786165898610157247313186517684519209394778905220108857540407281173 : Int) * 1099511627776 < ((1631640315204 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105937281185421385720274937870905763192250474529267531380342031788432230628301469450896969965097987514404492538276795133354077157835083053888470282020685831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P00AtanPositive.lo) = N3.frac (1631640315204) 1099511627776 := root129_rdn_cert (1631640315204 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1631640315206 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 222642215064825217021689134842269665070181427169249477265369195205721858271166751279875669797366148548440710701718070255995528676385749921030648128038035647319828135344603135 rfl
  have hInt17 : (486246524755391024184524116716047356283874382980276689772341682891311061365553658245913423781713413970358174822163066090138969144422353687911661100378173607713663153524357611 : Int) * 1099511627776 ≤ (1631640315206 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105024184785578584166631153810173010066704441639661308161908270740701134748941171663939666444456857582363046379450692852027118703857377923607537483658501952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G026082P00AtanPositive.hi) = N3.frac (1631640315206) 1099511627776 := root129_rup_cert (1631640315206 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P00AtanValue.lo = N3.frac (407910078801) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G026082P00AtanValue.hi = N3.frac (815820157603) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631640315204 : Int) * 274877906944 = (407910078801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P00AtanPositive.lo) = q11EdgeS002G026082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631640315206 : Int) * 549755813888 = (815820157603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P00AtanPositive.hi) = q11EdgeS002G026082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P00 : EV := ⟨⟨((-125299661989 : Rat) / 549755813888), ((-250599323975 : Rat) / 1099511627776)⟩, ⟨((840345827143 : Rat) / 1099511627776), ((105043228393 : Rat) / 137438953472)⟩, ⟨((407910078801 : Rat) / 274877906944), ((815820157603 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G026082P00AtU_exact : edge q11EdgeS002G026082P00U q11EdgeS002G026082Y = q11EdgeS002G026082P00 := by
  refine q11Edge082_exact q11EdgeS002G026082P00U q11EdgeS002G026082Y q11EdgeS002G026082P00LogArgument q11EdgeS002G026082P00AtanArgument q11EdgeS002G026082P00LogValue q11EdgeS002G026082P00AtanValue q11EdgeS002G026082P00
    q11EdgeS002G026082P00LogArgument_exact q11EdgeS002G026082P00AtanArgument_exact q11EdgeS002G026082P00LogValue_exact q11EdgeS002G026082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P00U = N3.frac (10768589004691106201679) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (10768589004691106201679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10768589004691106201679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P00LogValue.lo = N3.frac (840345827143) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G026082P00LogValue.hi = N3.frac (105043228393) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (840345827143 : Int) * (1099511627776 : Int) = (840345827143 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) = N3.frac (840345827143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (105043228393 : Int) * (137438953472 : Int) = (105043228393 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) = N3.frac (105043228393) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P00AtanValue.lo = N3.frac (407910078801) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G026082P00AtanValue.hi = N3.frac (815820157603) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((840345827143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259165800633 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) - (1 : Rat)) = N3.frac (-259165800633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10768589004691106201679 : Int) * (-259165800633 : Int) * (5534403579365202698955107860480000 : Int) = (-2790849991088491131612569603862807 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2790849991088491131612569603862807) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (407910078801 : Int) * (2161876398189532304279339008 : Int) = (597443595385689964307109375 : Int) * 1006702146581156321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.lo) = N3.frac (597443595385689964307109375) (2161876398189532304279339008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2161876398189532304279339008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2790849991088491131612569603862807 : Int) * 2161876398189532304279339008 + (597443595385689964307109375 : Int) * 5534403579365202698955107860480000) * (5534403579365202698955107860480000 : Int) = (-1261394386901124822986369603862807 : Int) * 5534403579365202698955107860480000 * 2161876398189532304279339008 := rfl
  have hBridge57 : ((q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.lo)) = N3.frac (-1261394386901124822986369603862807) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((105043228393 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-32395725079 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) - (1 : Rat)) = N3.frac (-32395725079) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (40694143965920608080552263680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10768589004691106201679 : Int) * (-32395725079 : Int) * (40694143965920608080552263680000 : Int) = (-20520955816747959872116753659273 : Int) * 5033510732905781605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) - (1 : Rat))) = N3.frac (-20520955816747959872116753659273) (40694143965920608080552263680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (815820157603 : Int) * (4323752796379064608558678016 : Int) = (1194887190772844573952578125 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.hi) = N3.frac (1194887190772844573952578125) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (40694143965920608080552263680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691800447420650337369388482560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20520955816747959872116753659273 : Int) * 4323752796379064608558678016 + (1194887190772844573952578125 : Int) * 40694143965920608080552263680000) * (691800447420650337369388482560000 : Int) = (-157674298361060185993572312207641 : Int) * 40694143965920608080552263680000 * 4323752796379064608558678016 := rfl
  have hBridge77 : ((q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.hi)) = N3.frac (-157674298361060185993572312207641) (691800447420650337369388482560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-250599323978 : Int) * 5534403579365202698955107860480000 ≤ (-1261394386901124822986369603862807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177980247987972202398720634912768 rfl
  have hInt80 : (-1261394386901124822986369603862807 : Int) * 1099511627776 < ((-250599323978 : Int)+1) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4356423331377230496556387225567231 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.lo))) = N3.frac (-250599323978) 1099511627776 := root129_rdn_cert (-250599323978 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691800447420650337369388482560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-250599323975 : Int)-1) * 691800447420650337369388482560000 < (-157674298361060185993572312207641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501333372147075057469033843523583 rfl
  have hInt84 : (-157674298361060185993572312207641 : Int) * 1099511627776 ≤ (-250599323975 : Int) * 691800447420650337369388482560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190467075273575279900354639036416 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.hi))) = N3.frac (-250599323975) 1099511627776 := root129_rup_cert (-250599323975 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P00.g.lo = N3.frac (-125299661989) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-250599323978 : Int) * 549755813888 = (-125299661989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.lo))) = q11EdgeS002G026082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P00.g.hi = N3.frac (-250599323975) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-250599323975 : Int) * 1099511627776 = (-250599323975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P00AtanValue.hi))) = q11EdgeS002G026082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P00.l.lo = N3.frac (840345827143) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (840345827143 : Int) * 1099511627776 = (840345827143 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.lo) = q11EdgeS002G026082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P00.l.hi = N3.frac (105043228393) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (105043228393 : Int) * 137438953472 = (105043228393 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P00LogValue.hi) = q11EdgeS002G026082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P00.a.lo = N3.frac (407910078801) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407910078801 : Int) * 274877906944 = (407910078801 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G026082P00AtanValue.lo = q11EdgeS002G026082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P00.a.hi = N3.frac (815820157603) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815820157603 : Int) * 549755813888 = (815820157603 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G026082P00AtanValue.hi = q11EdgeS002G026082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P00_exact : edge (q11EdgeS002G026082X - pinnedEdge 0) q11EdgeS002G026082Y = q11EdgeS002G026082P00 := by
  rw [q11EdgeS002G026082P00U_exact]
  exact q11EdgeS002G026082P00AtU_exact

end Li2Lean.P0.Q11Data
end
